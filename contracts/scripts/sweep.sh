#!/usr/bin/env bash
# Runs the verifiers on a signature at each leaf of windows of consecutive leaves.
#
#     contracts/scripts/sweep.sh [--key <name>]
#     contracts/scripts/sweep.sh --from <leaf> --count <n> [--key <name>]
#
# The generator in xmss/ signs a message at each leaf of a window, under a key that is pruned to
# the window, with leanVM. Then test_Sweep, in test/VerifierConformance.sol, runs each verifier
# on every signature: the two in Solidity and the three builds of the verifier of sys-asm. It
# fails unless a verifier accepts all of them, at the leaves of each window in order.
#
# The vectors have a case at each leaf that a path can go wrong at alone. This run is a sample
# of the 2^32 leaves around them, with real siblings below the size of a window. Without --from
# and --count it has 23 windows, which are 24,576 leaves:
#
#     the first 2,048 leaves, which go across 2^k for k from 1 to 10
#     1,024 leaves across 2^k, half of them on each side, for k from 11 to 31
#     the last 1,024 leaves, up to 0xffffffff
#
# With --from and --count it has that window alone.
#
# A key comes from a public seed, and --key gives other keys, so the run can be repeated under
# as many keys as wanted.
#
# The signatures of the sample take 40 MB, in sweep/, which git ignores, and about 25 minutes of
# CPU time to sign, 2 on 16 cores. The test takes a minute more, most of it on the verifier with
# loops. So the run isn't part of `forge test`. The workflow .github/workflows/nightly.yml runs
# it each night, under the keys of the name that it draws for that night.
set -euo pipefail

usage() {
  echo "usage: $0 [--from <leaf> --count <n>] [--key <name>]" >&2
  exit 2
}

contracts=$(cd "$(dirname "$0")/.." && pwd)
from=
count=
key=
while [[ $# -gt 0 ]]; do
  [[ $# -ge 2 ]] || usage
  case $1 in
    --from) from=$2 ;;
    --count) count=$2 ;;
    --key) key=$2 ;;
    *) usage ;;
  esac
  shift 2
done
# The numbers and the name of a key go into the name of a directory.
number='^(0x[0-9a-f]+|[0-9]+)$'
[[ $key =~ ^[A-Za-z0-9_-]*$ ]] || usage

# The windows, each as its first leaf and its number of leaves.
windows=()
if [[ -n $from || -n $count ]]; then
  [[ $from =~ $number && $count =~ $number ]] || usage
  run=from-$from-count-$count
  windows+=("$((from)) $((count))")
else
  run=sample
  windows+=("0 2048")
  for k in $(seq 11 31); do
    windows+=("$(((1 << k) - 512)) 1024")
  done
  windows+=("$(((1 << 32) - 1024)) 1024")
fi

# From contracts/, where the test reads it. A window has a directory of its own, named after
# its first leaf, and the ones of a run before are removed.
dir=sweep/$run${key:+-key-$key}
rm -rf "${contracts:?}/$dir"
(
  cd "$contracts/../xmss"
  cargo build --release --locked
  for window in "${windows[@]}"; do
    read -r first leaves <<<"$window"
    args=(sweep --from "$first" --count "$leaves" --out "$contracts/$dir/$(printf '%08x' "$first")")
    [[ -z $key ]] || args+=(--key "$key")
    cargo run --release --locked --quiet -- "${args[@]}"
  done
)

cd "$contracts"
LEANXMSS_SWEEP=$dir FOUNDRY_GAS_LIMIT=100000000000 forge test --match-test test_Sweep -vv
