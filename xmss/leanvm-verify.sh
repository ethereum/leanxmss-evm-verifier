#!/usr/bin/env bash
# Run the `verify` of leanVM's statement of leanXMSS on every case of vectors/cases.json, and on
# the signatures of leanxmss_pop.json.
#
#     xmss/leanvm-verify.sh [<leanvm-commit>]
#
# The statement is `formal/Statement/LeanXmss.lean` of leanVM, the Lean definition of the scheme
# that its security proof is about. This fails unless its `verifyWithKeccak` gives the output of
# every case, and accepts every signature of leanxmss_pop.json. The file of signatures is
# checked when vectors/ has one.
#
# It runs every case of each directory that has a case of cases.json. The generator's `check`
# fails on a case of those directories that the list doesn't have.
#
# leanVM is the one at the commit in vectors/leanvm/COMMIT, which is also the one that the
# generator signs with. Another commit can be given, to try a newer leanVM before following it.
#
# It needs `lake`, which elan installs with the Lean toolchain that the statement names at that
# commit. The statement imports Mathlib and VCVio. Mathlib comes built, from its cache, and
# VCVio is compiled here, which takes minutes. So the build is in xmss/leanvm-verify/build, or
# in $LEANVM_VERIFY_BUILD, and stays there for the next run. It takes 8 GB, most of them Mathlib.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/.." && pwd)
vectors=$root/vectors
build=${LEANVM_VERIFY_BUILD:-$here/leanvm-verify/build}

die() {
  echo "error: $*" >&2
  exit 1
}

command -v lake >/dev/null || die "no lake: install elan, from https://lean-lang.org/install"

commit=${1:-$(<"$vectors/leanvm/COMMIT")}

# The directories of the cases, from the `path` of each one in the list.
mapfile -t dirs < <(grep -o '"path": "[^"]*"' "$vectors/cases.json" | cut -d'"' -f4 |
  sed 's|/[^/]*$||' | LC_ALL=C sort -u)
[[ ${#dirs[@]} -gt 0 ]] || die "no cases in $vectors/cases.json"
dirs=("${dirs[@]/#/$vectors/}")

# The statement and `fast_fields`, which it requires by path, from one archive of leanVM at
# that commit. Retried, so that a transient network error does not fail CI.
mkdir -p "$build"
if [[ ! -f $build/leanvm/COMMIT || $(<"$build/leanvm/COMMIT") != "$commit" ]]; then
  work=$(mktemp -d)
  trap 'rm -rf "$work"' EXIT
  curl -fsSL --retry 5 --retry-all-errors \
    "https://codeload.github.com/leanEthereum/leanVM/tar.gz/$commit" -o "$work/leanvm.tar.gz"
  mkdir "$work/src"
  tar -xzf "$work/leanvm.tar.gz" -C "$work/src" --strip-components=1
  rm -rf "$build/leanvm" "$build/lake-manifest.json"
  mkdir -p "$build/leanvm/formal"
  mv "$work/src/formal/Statement" "$work/src/formal/fast_fields" "$build/leanvm/formal/"
  echo "$commit" >"$build/leanvm/COMMIT"
fi
statement=$build/leanvm/formal/Statement

# The project is built in a copy, next to leanVM's sources and with the statement's toolchain.
cp "$here/leanvm-verify/lakefile.toml" "$here/leanvm-verify/VerifyCases.lean" "$build/"
cp "$statement/lean-toolchain" "$build/lean-toolchain"
cd "$build"

# Lake takes the revision of every package from the manifest of the statement, and writes them
# to the manifest of this project, which is checked here.
[[ -f lake-manifest.json ]] || lake -q update >/dev/null
revisions() { grep -o '"rev": "[0-9a-f]*"' "$1" | sort; }
diff <(revisions "$statement/lake-manifest.json") <(revisions lake-manifest.json) >/dev/null ||
  die "the packages aren't at the revisions of the statement's lake-manifest.json"

# Mathlib's cache has what Lean compiled of it, so only VCVio and the packages that it requires
# are compiled here, the first time.
lake -q exe cache get >/dev/null
lake -q build VerifyCases

signatures=()
[[ ! -f $vectors/leanxmss_pop.json ]] || signatures=("$vectors/leanxmss_pop.json")
echo "leanVM's statement at $commit, with $(<lean-toolchain):"
lake env lean --run VerifyCases.lean "${dirs[@]}" "${signatures[@]}"
echo "it gives the output of every case and accepts every signature"
