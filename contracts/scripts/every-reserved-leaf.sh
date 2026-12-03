#!/usr/bin/env bash
# Runs the verifier of sys-asm at every reserved leaf of a key.
#
#     contracts/scripts/every-reserved-leaf.sh [<key name>]
#
# The generator in xmss/ signs a message at each reserved leaf of one key, with leanVM. Then
# test_EveryReservedLeaf, in test/LeanXmssWrapper.t.sol, runs the test wrapper of sys-asm and
# the verifier with loops on every signature, and fails unless both accept all of them. It
# prints the lowest and the highest gas that the wrapper executes in, with their leaves.
#
# The key comes from a public seed, and a name gives another key, so the run can be repeated
# under as many keys as wanted.
#
# The signatures take 80 MB, in test/vectors/every_reserved_leaf, which git ignores, and about
# 7 hours of CPU time to sign, half an hour on 16 cores. So the run isn't part of `forge test`
# or of the CI of a push. The workflow .github/workflows/every-reserved-leaf.yml runs this
# script when someone starts it.
set -euo pipefail

contracts=$(cd "$(dirname "$0")/.." && pwd)
key=()
if [[ $# -gt 0 ]]; then
  key=(--key "$1")
fi

(cd "$contracts/../xmss" &&
  cargo run --release -- \
    --every-reserved-leaf "$contracts/test/vectors/every_reserved_leaf" "${key[@]}")

cd "$contracts"
LEANXMSS_EVERY_LEAF=true FOUNDRY_GAS_LIMIT=100000000000 \
  forge test --match-test test_EveryReservedLeaf -vv
