# Test format: leanXMSS verification at the last reserved leaf

Check a signature at the last reserved leaf of a 32-byte message under a public key.

The reserved leaves of a key are its first ones, and `reservedLeaves` in [`leanxmss_pop.json`](../../leanxmss_pop.json) says how many they are.
The index of the last one has every bit that the index of a reserved leaf can have.
So every node of the bottom path that those bits place is a right child, where at leaf 0 every node is a left child.
The index is also in the address of every hash of the bottom layer, where at leaf 0 it is zero.

These are the 66 cases of [`leaf0/verify`](../../leaf0/verify/format.md) built again at this leaf, from other random contents.
That file has the format, the condition and what each kind of case covers, and all of it holds here with this leaf in place of leaf 0.
Every name starts with `verify_leaf_last_`, followed by what the name of the case has there after `verify_leaf0_`.

Of leanVM's cases only two are at a reserved leaf, both at leaf 0.
So without these cases, a verifier that only verifies at the reserved leaves would have every rejection that reaches its codeword checks or its top layer at leaf 0.

## Where the cases come from

`LeanXmssReferenceTest`, in `contracts/test/LeanXmssReference.t.sol` of leanxmss-evm-verifier, builds them without a secret key, as it builds the ones at leaf 0.
Its `test_LastLeafCasesAreCommitted` fails when a file isn't the one it builds, and writes the files again when asked to.

The leaf depends on the number of reserved leaves, so the randomizers of these cases are in their files and nowhere else.
The tests read them there, and writing the files searches for them again.

The outputs are what both verifiers of that repository answer, the one with loops and the unrolled one.
leanVM's Rust `verify` gives the same outputs, with `cargo run --release -- --check` in `xmss/`.
So does the `verify` of leanVM's statement, with `xmss/leanvm-verify.sh`.
CI runs both on these files.
