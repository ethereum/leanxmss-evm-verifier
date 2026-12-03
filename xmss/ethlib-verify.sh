#!/usr/bin/env bash
# Run EthLib's leanXMSS `verify` on every `verify` case of contracts/test/vectors, and on the
# signatures of leanxmss_pop.json.
#
#     xmss/ethlib-verify.sh [<ethlib-commit>]
#
# EthLib's leanXMSS is the spec. The cases that this repository adds to EthLib's have the
# outputs that the Solidity verifiers answer, so this checks them against the spec itself. It
# fails unless EthLib's `verify` gives the output of every case, in every directory named
# `verify` under contracts/test/vectors, and accepts every signature of leanxmss_pop.json.
#
# EthLib is the one at the commit in contracts/test/vectors/ethlib/COMMIT. Another commit can be
# given, to try a newer EthLib before following it.
#
# It needs `lake`, which elan installs with the Lean toolchain that EthLib names at that commit.
# Only the leanXMSS modules of EthLib are built. They don't import Mathlib, so it takes seconds.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/.." && pwd)
vectors=contracts/test/vectors
commit=${1:-$(<"$root/$vectors/ethlib/COMMIT")}

command -v lake >/dev/null || {
  echo "error: no lake: install elan, from https://lean-lang.org/install" >&2
  exit 1
}

# One archive of EthLib at that commit, unpacked outside the tree. Retried, so that a transient
# network error does not fail CI.
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
curl -fsSL --retry 5 --retry-all-errors \
  "https://codeload.github.com/ethereum/EthLib/tar.gz/$commit" -o "$work/ethlib.tar.gz"
mkdir "$work/src"
tar -xzf "$work/ethlib.tar.gz" -C "$work/src" --strip-components=1

# The project is built in a copy, next to EthLib's sources and with its toolchain.
cp -R "$here/ethlib-verify" "$work/check"
mkdir "$work/check/ethlib"
mv "$work/src/EthLib" "$work/check/ethlib/EthLib"
cp "$work/src/lean-toolchain" "$work/check/lean-toolchain"
(cd "$work/check" && lake -q build verify-cases)

cd "$root"
mapfile -t dirs < <(find "$vectors" -type d -name verify | sort)
echo "EthLib's verify at $commit, with $(<"$work/check/lean-toolchain"):"
"$work/check/.lake/build/bin/verify-cases" "${dirs[@]}" "$vectors/leanxmss_pop.json"
echo "it gives the output of every case and accepts every signature"
