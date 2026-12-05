# Test format: leanXMSS verification at a reserved leaf with nodes on both sides

Check a signature at one reserved leaf of a 32-byte message under a public key.

The reserved leaves of a key are its first ones, and `reservedLeaves` in [`leanxmss_pop.json`](../../leanxmss_pop.json) says how many they are.
The index of this one is `0x5aa5` without the bits that the index of a reserved leaf can't have.
On the path of the bottom layer some nodes are left children and some are right children, in runs of one and of two.
At leaf 0 every node is a left child, and at the last reserved leaf, in [`leaf_last/verify`](../../leaf_last/verify/format.md), almost every one is a right child.

These are the 66 cases of [`leaf0/verify`](../../leaf0/verify/format.md) built again at this leaf, from other random contents.
That file has the format, the condition and what each kind of case covers, and all of it holds here with this leaf in place of leaf 0.
Every name starts with `verify_leaf_mixed_`, followed by what the name of the case has there after `verify_leaf0_`.

## Where the cases come from

`LeanXmssReferenceTest`, in `contracts/test/LeanXmssReference.t.sol` of leanxmss-evm-verifier, builds them without a secret key, as it builds the ones at leaf 0.
Its `test_MixedLeafCasesAreCommitted` fails when a file isn't the one it builds, and writes the files again when asked to.

The leaf depends on the number of reserved leaves, so the randomizers of these cases are in their files and nowhere else.
The tests read them there, and writing the files searches for them again.

The outputs are what both verifiers of that repository answer, the one with loops and the unrolled one.
leanVM's Rust `verify` gives the same outputs, with `cargo run --release -- --check` in `xmss/`.
So does the `verify` of leanVM's statement, with `xmss/leanvm-verify.sh`.
CI runs both on these files.
