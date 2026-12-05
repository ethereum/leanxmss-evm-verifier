#!/usr/bin/env bash
# Runs the verifiers on a signature at each leaf of a window of consecutive leaves.
#
#     contracts/scripts/sweep.sh [--from <leaf>] [--count <n>] [--key <name>] [--part <i>/<n>]
#
# The generator in xmss/ signs a message at each leaf of the window, under one key that is
# pruned to the window, with leanVM. Then test_Sweep, in test/VerifierConformance.t.sol, runs
# each verifier that has the test on every signature. It fails unless the verifier accepts all
# of them, at the leaves of the window in order.
#
# Without --from and --count the window is the first 2^15 leaves of the tree.
#
# The key comes from a public seed, and --key gives another key, so the run can be repeated
# under as many keys as wanted.
#
# The signatures of the default window take 53 MB, in test/sys-asm/sweep, which git ignores,
# and about 45 minutes of CPU time to sign, 3 and a half on 16 cores. The test takes a minute
# and a half more. So the run isn't part of `forge test`.
#
# --part signs and runs only the i-th of n parts of the window, from 1, so that the parts can
# run on different machines. Each part has a directory of its own. The workflow
# .github/workflows/every-reserved-leaf.yml runs 8 parts on every pull request, each in a job of
# its own.
set -euo pipefail

usage() {
  echo "usage: $0 [--from <leaf>] [--count <n>] [--key <name>] [--part <i>/<n>]" >&2
  exit 2
}

contracts=$(cd "$(dirname "$0")/.." && pwd)
from=0
count=32768
key=
part=1/1
while [[ $# -gt 0 ]]; do
  [[ $# -ge 2 ]] || usage
  case $1 in
    --from) from=$2 ;;
    --count) count=$2 ;;
    --key) key=$2 ;;
    --part) part=$2 ;;
    *) usage ;;
  esac
  shift 2
done
# The names of a key and of a part go into the name of a directory.
[[ $from =~ ^(0x[0-9a-f]+|[0-9]+)$ && $count =~ ^(0x[0-9a-f]+|[0-9]+)$ ]] || usage
[[ $key =~ ^[A-Za-z0-9_-]*$ && $part =~ ^[0-9]+/[0-9]+$ ]] || usage

# From contracts/, where the test reads it.
dir=test/sys-asm/sweep/from-$from-count-$count${key:+-key-$key}/part-${part%/*}-of-${part#*/}
args=(sweep --from "$from" --count "$count" --part "$part" --out "$contracts/$dir")
[[ -z $key ]] || args+=(--key "$key")

(cd "$contracts/../xmss" && cargo run --release --locked -- "${args[@]}")

cd "$contracts"
LEANXMSS_SWEEP=$dir FOUNDRY_GAS_LIMIT=100000000000 forge test --match-test test_Sweep -vv
