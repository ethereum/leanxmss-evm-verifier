# Test format: leanXMSS signatures that only the check of the leaf index rejects

Check a signature of a 32-byte message under a public key, at a leaf past the first bottom tree, which doesn't verify.

These cases are for the verifier that the registration contracts of [ethereum/sys-asm](https://github.com/ethereum/sys-asm) include, `src/common/leanxmss.eas`.
They follow its code and not the spec, so all they say about another verifier is that it must reject them.

That verifier only verifies at the reserved leaves of a key, which are its first ones.
It checks the leaf index first, with a mask over its four bytes.
What it does with the index after that is the spec's only in the first bottom tree, which has the leaves below 2^16:

- The bottom layer hashes with the four index bytes in its addresses, as the spec does.
- The bottom path takes its sides from the first two index bytes, and shifts those two in the addresses of its nodes. The last two stay as they are. The spec shifts the four bytes as one number.
- The top layer runs at index zero. The spec gives it the index of the bottom tree, which is the last two index bytes.

So a signature that verifies at a leaf past the first bottom tree is rejected twice, by the mask and by the code after it.
The cases `past_bit_<k>` of [`reserved/verify`](../../reserved/verify/format.md) are such signatures, and the verifier rejects them without the bits of the mask for the last two index bytes.
Those bits need cases that the code after the mask accepts.

The cases have the format of leanVM's `verify` cases and aren't part of leanVM.

## Test case format

```yaml
input:
  public_key: Bytes32 -- the public key
  message: Bytes32 -- the message
  signature: Bytes2404 -- the signature, whose leaf index is a power of two from 2^16 on
output: bool -- whether the signature verifies, which is false in every case
```

All bytes are hex strings prefixed with `0x`.

A file has the three fields in this order, with each value in single quotes, and a newline after the output.
The loaders in leanxmss-evm-verifier and in sys-asm split a file on its quotes, so they depend on this.

## Cases

There are 16 cases, named `verify_index_check_bit_<k>` for `k` from 16 to 31.
The signature of bit `k` is at the leaf `2^k`, so the mask rejects it at one bit.

The verifier accepts the signature when its mask doesn't have that bit.
Both of its digests are codewords, at the addresses the code hashes them with, and the public key has the root that the code reaches.
The spec reaches another root in the bottom layer, so the signature doesn't verify, and the output is false.

## Where the cases come from

`LeanXmssWrapperTest`, in `contracts/test/LeanXmssWrapper.t.sol` of leanxmss-evm-verifier, builds them without a secret key.
The chain values and the siblings are random, and the roots are the ones that `LeanXmssSysAsmModel`, a model of the code written in Solidity, reaches.
Its `test_IndexCheckCasesAreCommitted` fails when a file isn't the one it builds, and writes the files again when asked to.

`test_OnlyTheMaskRejectsTheIndexCheckCases` runs each case on the bytecode of the verifier's test wrapper with other masks:

- The wrapper rejects it.
- The wrapper assembled with the mask of the first two index bytes alone accepts it.
- The wrapper whose mask only lacks the bit of the case accepts it.
- The wrapper whose mask lacks any other bit of the last two index bytes rejects it.

Both Solidity verifiers reject every case, and so does leanVM's Rust `verify`, with `cargo run --release -- --check` in `xmss/`.
The `verify` of leanVM's statement rejects them too, with `xmss/leanvm-verify.sh`.
CI runs both on these files.
