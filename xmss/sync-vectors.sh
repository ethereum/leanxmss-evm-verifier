#!/usr/bin/env bash
# Copy leanVM's leanXMSS test files at one release, or check the copy.
#
#     xmss/sync-vectors.sh <leanvm-tag>
#     xmss/sync-vectors.sh --check
#
# leanVM tests its leanXMSS on two files of crates/lean_xmss/tests/lean_xmss. known_answer.hex
# has a public key and a signature that verifies, and known_answer_rejects.hex has cases that
# don't verify. This script replaces vectors/leanvm/xmss with the two files, byte for byte, and
# with a `verify` case for each of their signatures, in the format that the loaders here and in
# sys-asm read. It records the tag in vectors/leanvm/RELEASE, and the commit that the tag points
# to in vectors/leanvm/COMMIT. leanVM has no sums of the two files, so the commit is what pins
# them.
#
# known_answer.hex doesn't have the message of its signature. It is m[i] = 7i + 3, as leanVM's
# test builds it. A reject has its message, so the script fails unless every reject that doesn't
# change the message has that one.
#
# With --check, it copies nothing. It fails unless:
#   - vectors/leanvm/xmss is what it would write at the commit in COMMIT, with no file changed,
#     missing or added,
#   - the leanVM crates of xmss/Cargo.toml are at the tag in RELEASE,
#   - xmss/Cargo.lock has them at the commit in COMMIT,
#   - the tag still points to that commit in leanVM.
# So the cases, the statement and the signer are leanVM's at one commit.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
dest="$here/../vectors/leanvm"
repo=https://github.com/leanEthereum/leanVM
# Where leanVM has the two files, in one place, since leanVM may move them.
files=crates/lean_xmss/tests/lean_xmss
# The rejects that format.md describes. A release with other ones needs its text changed.
described=(leaf_index randomizer first_chain_value last_chain_value first_path_node
  last_path_node root public_param message digit_sum_146 digit_sum_148)
# Hex digits of a public key and of a message, which are 36 bytes, and of a signature, which is
# 1894.
key_digits=72
message_digits=72
signature_digits=3788

die() {
  echo "error: $*" >&2
  exit 1
}

# The commit that a tag of leanVM points to, or nothing if leanVM has no such tag. An annotated
# tag has two lines: the tag object, and the commit on the line that ends in ^{}.
commit_of() { # <tag>
  local refs try
  for try in 1 2 3 4 5; do
    if refs=$(git ls-remote "$repo" "refs/tags/$1" "refs/tags/$1^{}"); then
      awk -v tag="refs/tags/$1" '
        $2 == tag "^{}" { peeled = $1 }
        $2 == tag { plain = $1 }
        END { print peeled ? peeled : plain }' <<<"$refs"
      return
    fi
    sleep "$try"
  done
  die "can't read the tags of $repo"
}

check=false
if [[ "${1:-}" == "--check" ]]; then
  check=true
  tag=$(<"$dest/RELEASE")
  commit=$(<"$dest/COMMIT")
  crates=$(grep -cF "git = \"$repo\"" "$here/Cargo.toml" || true)
  tagged=$(grep -cF "git = \"$repo\", tag = \"$tag\"" "$here/Cargo.toml" || true)
  [[ $crates -gt 0 && $crates == "$tagged" ]] ||
    die "the leanVM crates of xmss/Cargo.toml aren't at the tag in RELEASE, $tag"
  locked=$(grep -cF "source = \"git+$repo?" "$here/Cargo.lock" || true)
  pinned=$(grep -cFx "source = \"git+$repo?tag=$tag#$commit\"" "$here/Cargo.lock" || true)
  [[ $locked -gt 0 && $locked == "$pinned" ]] ||
    die "xmss/Cargo.lock doesn't have the leanVM crates at the commit in COMMIT, $commit"
else
  tag=${1:?usage: sync-vectors.sh <leanvm-tag> | --check}
fi

pointed=$(commit_of "$tag")
[[ -n $pointed ]] || die "leanVM has no tag $tag"
if $check; then
  [[ $pointed == "$commit" ]] ||
    die "the tag $tag of leanVM points to $pointed, and COMMIT has $commit"
else
  commit=$pointed
fi

# One archive of leanVM at that commit, unpacked outside the tree. Retried, so that a transient
# network error does not fail CI.
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
curl -fsSL --retry 5 --retry-all-errors \
  "https://codeload.github.com/leanEthereum/leanVM/tar.gz/$commit" -o "$work/leanvm.tar.gz"
mkdir "$work/src"
tar -xzf "$work/leanvm.tar.gz" -C "$work/src" --strip-components=1

src=$work/src/$files
[[ -f $src/known_answer.hex && -f $src/known_answer_rejects.hex ]] ||
  die "no known_answer.hex and known_answer_rejects.hex in $files of leanVM at $commit"

# What vectors/leanvm/xmss has to be, written outside the tree.
out=$work/xmss
mkdir -p "$out/verify"
cp "$src/known_answer.hex" "$src/known_answer_rejects.hex" "$out/"

# Whether $1 is $2 hex digits, in lower case as the cases have them.
hex() { # <text> <digits>
  [[ ${#1} -eq $2 && $1 =~ ^[0-9a-f]+$ ]]
}

# Writes a case, in the flat form that the loaders split on its quotes.
write_case() { # <name> <public key> <message> <signature> <output>
  hex "$2" "$key_digits" && hex "$3" "$message_digits" && hex "$4" "$signature_digits" ||
    die "$1 isn't a public key, a message and a signature in hex"
  mkdir "$out/verify/$1"
  printf "input:\n  public_key: '0x%s'\n  message: '0x%s'\n  signature: '0x%s'\noutput: %s\n" \
    "$2" "$3" "$4" "$5" >"$out/verify/$1/data.yaml"
}

# The message of the known answer: m[i] = 7i + 3.
message=$(for i in {0..35}; do printf '%02x' $(((7 * i + 3) % 256)); done)

mapfile -t known <"$src/known_answer.hex"
[[ ${#known[@]} -eq 2 ]] || die "known_answer.hex isn't a public key and a signature"
write_case verify_valid "${known[0]}" "$message" "${known[1]}" true

# A reject is a line: its name, and then a public key, a message and a signature in hex.
names=()
while read -r name fields || [[ -n $name ]]; do
  fields=${fields// /}
  key=${fields:0:key_digits}
  signed=${fields:key_digits:message_digits}
  signature=${fields:key_digits+message_digits}
  # Only the reject named `message` changes the message.
  if [[ $name == message ]]; then
    [[ $signed != "$message" ]] || die "the reject message has the message of the known answer"
  else
    [[ $signed == "$message" ]] || die "the reject $name has another message than m[i] = 7i + 3"
  fi
  write_case "verify_reject_$name" "$key" "$signed" "$signature" false
  names+=("$name")
done <"$src/known_answer_rejects.hex"
[[ "${names[*]}" == "${described[*]}" ]] ||
  die "the rejects of leanVM at $commit aren't the ones that format.md describes: ${names[*]}"

cat >"$out/verify/format.md" <<'EOF'
# Test format: leanXMSS verification, on leanVM's cases

Check a signature of a 36-byte message under a public key.

The cases are leanVM's, in another format.
leanVM tests its leanXMSS on two files, which are next to this directory as leanVM has them:

- [`known_answer.hex`](../known_answer.hex) has a public key and a signature that verifies, one per line.
- [`known_answer_rejects.hex`](../known_answer_rejects.hex) has 11 cases that don't verify, one per line: a name, a public key, a message and a signature.

`xmss/sync-vectors.sh` of leanxmss-evm-verifier copies the two files from leanVM at the release in [`RELEASE`](../../RELEASE), and writes one case here for each of the 12 signatures.
With `--check` it fails unless the files and the cases are the ones it would write, and CI runs that.

## Test case format

```yaml
input:
  public_key: Bytes36 -- the public key
  message: Bytes36 -- the message
  signature: Bytes1894 -- the signature, which carries its leaf index
output: bool -- whether the signature verifies
```

All bytes are hex strings prefixed with `0x`.

A file has the three fields in this order, with each value in single quotes, and a newline after the output.
The loaders in leanxmss-evm-verifier and in sys-asm split a file on its quotes, so they depend on this.

## Cases

`verify_valid` is the known answer, which verifies.
Its key is the one that the spec gives for the seed `S[i] = 37i + 11`, over the 2^32 leaves, and its signature is at the leaf `0xa5c37e19`.
`known_answer.hex` doesn't have the message.
It is `m[i] = 7i + 3`, as leanVM's test builds it, and the script fails unless every reject that keeps the message has that one.

`verify_reject_<name>` is the reject of that name, and its output is `false`.
Each one is the known answer with a change:

| Name | What changes |
| --- | --- |
| `leaf_index`, `randomizer`, `first_chain_value`, `last_chain_value`, `first_path_node`, `last_path_node` | one byte of that part of the signature |
| `root`, `public_param` | one byte of that half of the public key |
| `message` | one byte of the message |
| `digit_sum_146`, `digit_sum_148` | the randomizer and the chain values |

In the two `digit_sum` cases the digest isn't a codeword.
Its 72 digits sum to 146 and to 148, and the digits of a codeword sum to 147.
The chain values are the key's at the digits of that digest, so the leaf, the path and the root don't change.
The check of the sum is then the only one that rejects the signature.

leanVM made those two with the secret key, so its test key is opened at three digests at that leaf.
The key is a test key, and its seed is public.
EOF

if $check; then
  diff -r "$out" "$dest/xmss" ||
    die "vectors/leanvm/xmss isn't what this script writes from leanVM at $commit"
  # Nothing else may be next to it.
  diff <(printf '%s\n' COMMIT RELEASE xmss) <(ls "$dest") ||
    die "vectors/leanvm has other files than RELEASE, COMMIT and xmss"
  echo "vectors/leanvm/xmss matches leanVM at $tag, $commit"
  exit 0
fi

rm -rf "$dest/xmss"
mkdir -p "$dest"
cp -R "$out" "$dest/xmss"
echo "$tag" >"$dest/RELEASE"
echo "$commit" >"$dest/COMMIT"
echo "copied leanVM's two files at $tag, $commit, and wrote $((${#names[@]} + 1)) verify cases"
