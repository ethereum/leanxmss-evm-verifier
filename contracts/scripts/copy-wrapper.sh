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
#
# It also assembles the wrapper with another mask in the check of the leaf index, to
# test/vectors/sys-asm/leanxmss_test_two_byte_mask/main.hex. The verifier rejects a leaf that
# isn't reserved with a mask over the four index bytes, `not_reserved`. That wrapper has the
# mask without the bits of the last two bytes, so it accepts a signature past the first bottom
# tree when the rest of the code does, which the tests of the index check need.
#
# The assembler is geas, the one that sys-asm's `make geas` builds in bin/. GEAS sets another.
set -euo pipefail

src=$(cd "${1:?usage: copy-wrapper.sh <path to sys-asm>}" && pwd)
dest="$(cd "$(dirname "$0")/.." && pwd)/test/vectors/sys-asm"
# What the wrapper is built from, and what it is built to.
built=(bytecode/leanxmss_test src/common)

[[ -f "$src/bytecode/leanxmss_test/main.hex" ]] || {
  echo "error: no bytecode/leanxmss_test/main.hex in $src" >&2
  exit 1
}
geas=${GEAS:-$(echo "$src"/bin/geas-*)}
[[ -x "$geas" ]] || {
  echo "error: no geas in $src/bin: run \`make geas\` there, or set GEAS" >&2
  exit 1
}

# geas only reads the files of the directory it runs in, so the sources are assembled in a copy.
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp -R "$src/src/common" "$work/common"
assemble() {
  (cd "$work/common" && "$geas" -a -no-nl -o "$work/$1" leanxmss_test.eas)
}

# The copy must assemble to the wrapper of the checkout, so that the wrapper with the other
# mask differs from it in the mask alone.
assemble same.hex
cmp -s "$work/same.hex" "$src/bytecode/leanxmss_test/main.hex" || {
  echo "error: src/common doesn't assemble to bytecode/leanxmss_test/main.hex in $src" >&2
  exit 1
}

define='#define not_reserved = '
mask=$(sed -n "s/^$define\(0x[0-9a-f]\{8\}\)\$/\1/p" "$work/common/leanxmss.eas")
[[ -n "$mask" ]] || {
  echo "error: no \`${define}0x...\` of four bytes in src/common/leanxmss.eas" >&2
  exit 1
}
two_bytes=$(printf '0x%08x' $((mask & 0xffff0000)))
sed -i "s/^$define$mask\$/$define$two_bytes/" "$work/common/leanxmss.eas"
assemble two_byte_mask.hex

mkdir -p "$dest/leanxmss_test" "$dest/leanxmss_test_two_byte_mask"
cp "$src/bytecode/leanxmss_test/main.hex" "$dest/leanxmss_test/main.hex"
cp "$work/two_byte_mask.hex" "$dest/leanxmss_test_two_byte_mask/main.hex"

# A checkout whose wrapper isn't the one of its commit is recorded as dirty.
commit=$(git -C "$src" rev-parse HEAD)
if [[ -n "$(git -C "$src" status --porcelain -- "${built[@]}")" ]]; then
  commit="$commit-dirty"
fi
echo "$commit" >"$dest/COMMIT"
echo "copied the wrapper at $commit, and assembled it with the mask $two_bytes for $mask"
(cd "$dest" && sha256sum leanxmss_test/main.hex leanxmss_test_two_byte_mask/main.hex)
