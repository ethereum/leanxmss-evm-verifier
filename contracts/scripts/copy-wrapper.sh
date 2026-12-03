#!/usr/bin/env bash
# Copies the test wrapper of sys-asm's leanXMSS verifier from a checkout of ethereum/sys-asm.
#
#     contracts/scripts/copy-wrapper.sh <path to sys-asm>
#
# The registration contracts of sys-asm include a verifier written in geas, which only verifies
# at the reserved leaves of a key. sys-asm also assembles it alone, behind a wrapper that takes
# `key (32) ‖ message (32) ‖ signature (2404)` and returns the word 1 or reverts with no data.
# test/LeanXmssWrapper.t.sol runs the tests of the verifier with loops on that bytecode.
#
# This script writes the wrapper's runtime code, as sys-asm builds it, to
# test/vectors/sys-asm/leanxmss_test/main.hex, and the commit it comes from to COMMIT next to
# it. Run it again after any change to src/common/leanxmss.eas in sys-asm, and then the tests.
set -euo pipefail

src=$(cd "${1:?usage: copy-wrapper.sh <path to sys-asm>}" && pwd)
dest="$(cd "$(dirname "$0")/.." && pwd)/test/vectors/sys-asm"
# What the wrapper is built from, and what it is built to.
built=(bytecode/leanxmss_test src/common)

[[ -f "$src/bytecode/leanxmss_test/main.hex" ]] || {
  echo "error: no bytecode/leanxmss_test/main.hex in $src" >&2
  exit 1
}

mkdir -p "$dest/leanxmss_test"
cp "$src/bytecode/leanxmss_test/main.hex" "$dest/leanxmss_test/main.hex"

# A checkout whose wrapper isn't the one of its commit is recorded as dirty.
commit=$(git -C "$src" rev-parse HEAD)
if [[ -n "$(git -C "$src" status --porcelain -- "${built[@]}")" ]]; then
  commit="$commit-dirty"
fi
echo "$commit" >"$dest/COMMIT"
echo "copied the wrapper at $commit"
(cd "$dest" && sha256sum leanxmss_test/main.hex)
