#!/usr/bin/env bash
# Runs the verifier of sys-asm at every reserved leaf of a key.
#
#     contracts/scripts/every-reserved-leaf.sh [--key <name>] [--part <i>/<n>]
#
# The generator in xmss/ signs a message at each reserved leaf of one key, with leanVM. Then
# test_EveryReservedLeaf, in test/LeanXmssWrapper.t.sol, runs the test wrapper of sys-asm and
# the verifier with loops on every signature, and fails unless both accept all of them. It
# prints the lowest and the highest gas that the wrapper executes in, with their leaves.
#
# The key comes from a public seed, and --key gives another key, so the run can be repeated
# under as many keys as wanted.
#
# The signatures take 80 MB, in test/vectors/every_reserved_leaf, which git ignores, and about
# 7 hours of CPU time to sign, half an hour on 16 cores. So the run isn't part of `forge test`.
#
# --part signs and runs only the i-th of n parts of the leaves, from 1, so that the parts can
# run on different machines. The workflow .github/workflows/every-reserved-leaf.yml runs 8 parts
# on every pull request, each in a job of its own.
set -euo pipefail

usage() {
  echo "usage: $0 [--key <name>] [--part <i>/<n>]" >&2
  exit 2
}

contracts=$(cd "$(dirname "$0")/.." && pwd)
part=1/1
args=(--every-reserved-leaf "$contracts/test/vectors/every_reserved_leaf")
while [[ $# -gt 0 ]]; do
  [[ $# -ge 2 ]] || usage
  case $1 in
    --key) args+=(--key "$2") ;;
    --part) part=$2 ;;
    *) usage ;;
  esac
  shift 2
done
args+=(--part "$part")

(cd "$contracts/../xmss" && cargo run --release -- "${args[@]}")

cd "$contracts"
LEANXMSS_EVERY_LEAF=true LEANXMSS_EVERY_LEAF_PART=$part FOUNDRY_GAS_LIMIT=100000000000 \
  forge test --match-test test_EveryReservedLeaf -vv
