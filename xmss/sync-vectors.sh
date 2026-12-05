#!/usr/bin/env bash
# Copy leanVM's leanXMSS test vectors at one commit, or check the copy.
#
#     xmss/sync-vectors.sh <leanvm-commit>
#     xmss/sync-vectors.sh --check
#
# Replaces contracts/test/vectors/leanvm/xmss with the `verify` and `signature_index` cases that
# leanVM has at that commit, checks every case against leanVM's SHA256SUMS, and records the
# commit in contracts/test/vectors/leanvm/COMMIT.
#
# With --check, it copies nothing: it fails unless contracts/test/vectors/leanvm/xmss is exactly
# those cases at the commit in COMMIT, with no file changed, missing or added. It also fails
# unless that commit is the `rev` of both crates in xmss/Cargo.toml, so the cases, the statement
# and the signer are leanVM's at one commit.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
dest="$here/../contracts/test/vectors/leanvm"
# Where leanVM has the cases, in one place, since leanVM will probably move them.
cases=crates/lean_xmss/tests/lean_xmss/ethlib
# The operations LeanXmss.sol implements.
operations=(verify signature_index)

check=false
if [[ "${1:-}" == "--check" ]]; then
  check=true
  commit=$(<"$dest/COMMIT")
  revs=$(sed -n 's|.*leanEthereum/leanVM", rev = "\([0-9a-f]*\)".*|\1|p' "$here/Cargo.toml" |
    sort -u)
  if [[ "$revs" != "$commit" ]]; then
    echo "error: the crates of xmss/Cargo.toml aren't at the commit in COMMIT, $commit" >&2
    exit 1
  fi
else
  commit=${1:?usage: sync-vectors.sh <leanvm-commit> | --check}
fi

# One archive of leanVM at that commit, unpacked outside the tree. Retried, so that a transient
# network error does not fail CI.
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
curl -fsSL --retry 5 --retry-all-errors \
  "https://codeload.github.com/leanEthereum/leanVM/tar.gz/$commit" -o "$work/leanvm.tar.gz"
tar -xzf "$work/leanvm.tar.gz" -C "$work"

src=$(echo "$work"/*/"$cases")
[[ -d "$src" ]] || {
  echo "error: no $cases in leanVM at $commit" >&2
  exit 1
}

# The digests leanVM pins must hold before anything is copied or compared.
for operation in "${operations[@]}"; do
  (cd "$src" && grep " $operation/" SHA256SUMS | sha256sum --quiet -c -)
done

if $check; then
  status=0
  for operation in "${operations[@]}"; do
    diff -r "$src/$operation" "$dest/xmss/$operation" || status=1
  done
  # Nothing else may sit next to the copied operations.
  diff <(printf '%s\n' "${operations[@]}" | sort) <(ls "$dest/xmss") || status=1
  if [[ "$status" -ne 0 ]]; then
    echo "error: contracts/test/vectors/leanvm/xmss is not leanVM's cases at $commit" >&2
    exit 1
  fi
  echo "contracts/test/vectors/leanvm/xmss matches leanVM at $commit"
  exit 0
fi

rm -rf "$dest/xmss"
mkdir -p "$dest/xmss"
for operation in "${operations[@]}"; do
  cp -R "$src/$operation" "$dest/xmss/$operation"
  echo "copied $(find "$dest/xmss/$operation" -name data.yaml | wc -l) $operation cases"
done
echo "$commit" >"$dest/COMMIT"
