#!/usr/bin/env bash
# Copies the bytecode of sys-asm's leanXMSS verifier from a checkout of ethereum/sys-asm.
#
#     contracts/scripts/copy-wrapper.sh <path to sys-asm>
#     contracts/scripts/copy-wrapper.sh --check <path to sys-asm>
#
# The registration contracts of sys-asm include a verifier written in geas,
# src/common/leanxmss.eas. sys-asm also assembles it behind test wrappers, and this script copies
# the runtime code of each one to test/sys-asm/<name>/main.hex:
#
#     leanxmss_test                 key (36) ‖ message (36) ‖ signature (1894)
#     leanxmss_builder_test         the same with the offsets that the builder contract gives
#                                   the verifier, in memory full of 0xff
#     leanxmss_validator_test       the same for the validator contract
#     leanxmss_codeword_test        the codeword check alone, on a hash of 32 bytes
#     pq_builder_registrations      the builder contract
#     pq_validator_registrations    the validator contract
#
# The tests of test/SysAsmWrapper.t.sol run on the first four. The two contracts are what the
# scripts of their mutants and of the devnet compare with.
#
# The files are the ones of the commit that is checked out, whatever the working tree has, and
# test/sys-asm/COMMIT gets that commit. The script first assembles the sources of the commit
# again, with its Makefile and the geas that the Makefile names, and stops unless they give the
# bytecode that the commit has. `make build` in the checkout builds that geas in bin/, and GEAS
# names another one.
#
# With --check it writes nothing, and fails unless the files here are the ones of the checkout
# and COMMIT is its commit. CI runs it on a checkout at COMMIT, since a copy can't say by itself
# that it is what that commit gives.
#
# Run it again after a change of the verifier in sys-asm, and then scripts/gas-model.py and the
# tests.
set -euo pipefail

usage() {
  echo "usage: $0 [--check] <path to sys-asm>" >&2
  exit 2
}

check=
if [[ ${1:-} == --check ]]; then
  check=1
  shift
fi
[[ $# -eq 1 ]] || usage
src=$(cd "$1" && pwd)
dest="$(cd "$(dirname "$0")/.." && pwd)/test/sys-asm"
builds=(
  leanxmss_test leanxmss_builder_test leanxmss_validator_test leanxmss_codeword_test
  pq_builder_registrations pq_validator_registrations
)

fail() {
  echo "error: $*" >&2
  exit 1
}

commit=$(git -C "$src" rev-parse HEAD)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
git -C "$src" archive HEAD Makefile src bytecode | tar -x -C "$work"

version=$(sed -n 's/^GEAS_VERSION *?= *//p' "$work/Makefile")
[[ -n $version ]] || fail "no GEAS_VERSION in the Makefile of $src"
geas=${GEAS:-$src/bin/geas-$version}
[[ -x $geas ]] || fail "no geas at $geas: run \`make build\` in $src, or set GEAS"
geas=$(cd "$(dirname "$geas")" && pwd)/$(basename "$geas")

# The build writes over the bytecode of the commit, so that is kept apart.
mv "$work/bytecode" "$work/committed"
make -C "$work" --silent build "GEAS=$geas" >/dev/null
for build in "${builds[@]}"; do
  [[ -f $work/committed/$build/main.hex ]] || fail "no bytecode/$build/main.hex at $commit"
  cmp -s "$work/bytecode/$build/main.hex" "$work/committed/$build/main.hex" ||
    fail "the sources of $commit don't assemble to its bytecode/$build/main.hex"
done

if [[ -n $check ]]; then
  [[ $(cat "$dest/COMMIT") == "$commit" ]] ||
    fail "test/sys-asm/COMMIT is $(cat "$dest/COMMIT"), and the checkout is at $commit"
  for build in "${builds[@]}"; do
    cmp -s "$work/bytecode/$build/main.hex" "$dest/$build/main.hex" ||
      fail "test/sys-asm/$build/main.hex isn't the one of $commit"
  done
  # A directory that isn't one of the builds would be bytecode that no commit vouches for.
  for dir in "$dest"/*/; do
    name=$(basename "$dir")
    [[ " ${builds[*]} " == *" $name "* ]] ||
      fail "test/sys-asm/$name isn't a build that this script copies"
  done
  echo "test/sys-asm has the bytecode of sys-asm at $commit, which its sources assemble to"
  exit 0
fi

for build in "${builds[@]}"; do
  mkdir -p "$dest/$build"
  cp "$work/bytecode/$build/main.hex" "$dest/$build/main.hex"
done
echo "$commit" >"$dest/COMMIT"
echo "copied the bytecode of sys-asm at $commit"
(cd "$dest" && sha256sum "${builds[@]/%//main.hex}")
