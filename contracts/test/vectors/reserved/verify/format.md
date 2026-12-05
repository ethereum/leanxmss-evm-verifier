# Test format: leanXMSS verification at the reserved leaves and past them

Check a signature of a 32-byte message under a public key, at a reserved leaf or at a leaf that isn't reserved.

The reserved leaves of a key are its first ones, and `reservedLeaves` in [`leanxmss_pop.json`](../../leanxmss_pop.json) says how many they are.
The verifier that the registration contracts of [ethereum/sys-asm](https://github.com/ethereum/sys-asm) include only verifies at a reserved leaf.
Every case here is a signature that verifies, so that verifier accepts a case when its leaf is reserved and rejects it otherwise.
Of leanVM's valid cases only one is at a reserved leaf, leaf 0.

The cases have the format of leanVM's `verify` cases and aren't part of leanVM.

## Test case format

```yaml
input:
  public_key: Bytes32 -- the public key
  message: Bytes32 -- the message
  signature: Bytes2404 -- the signature
output: bool -- whether the signature verifies, which is true in every case
```

All bytes are hex strings prefixed with `0x`.

A file has the three fields in this order, with each value in single quotes, and a newline after the output.
The loaders in leanxmss-evm-verifier and in sys-asm split a file on its quotes, so they depend on this.

## Where the cases come from

The generator in `xmss/` of leanxmss-evm-verifier signs them with leanVM's implementation of leanXMSS, under eight keys whose seeds are public:

```sh
cargo run --release -- --reserved ../contracts/test/vectors/reserved/verify
```

It checks every signature with leanVM's Rust `verify`, and `cargo run --release -- --check` checks the files.
The `verify` of leanVM's statement accepts every case too, with `xmss/leanvm-verify.sh`.
CI runs both on the files.
The tests of `contracts/` run the cases on both Solidity verifiers, which accept all of them.

A leaf signs one message.
Each case has its own, the hash of its name, and no two cases are at the same leaf of the same key.

## Cases

Every name starts with `verify_reserved_`.
With `b` the number of bits that the index of a reserved leaf has, which is 15 for 2^15 reserved leaves:

| Name | Key | Leaf index | Cases |
| --- | --- | --- | --- |
| `bit_<k>` | first | `2^k`, for each of the `b` bits | `b` |
| `all_but_bit_<k>` | first | the `b` bits set but bit `k` | `b` |
| `last` | first | the last reserved leaf, with the `b` bits set | 1 |
| `past_bit_<k>` | first | `2^k`, for each of the other `32 - b` bits | `32 - b` |
| `drawn_<i>` | second | 16 reserved leaves drawn from a hash | 16 |
| `key_<letter>_first` | one of six more, `c` to `h` | leaf 0 | 6 |
| `key_<letter>_last` | the same | the last reserved leaf | 6 |
| `key_<letter>_drawn_<i>` | the same | 4 reserved leaves drawn from a hash, other than those two | 24 |
| `key_<letter>_past` | the same | a drawn leaf of the ones that follow the reserved leaves, as many as they are | 6 |

With 2^15 reserved leaves that is 106 cases: 83 at a reserved leaf and 23 past them.

### One bit of the index

Bit `l` of the index says whether the node of level `l` on the path of the bottom layer is a right child.
In `bit_<k>` one node is a right child, and in `all_but_bit_<k>` one node is a left child, among the ones that the bits of a reserved leaf place.
So every one of those nodes is on each side in some case, with the others on the other side.

### Leaves that aren't reserved

`past_bit_<k>` has one bit set that the index of a reserved leaf can't have.
A check of the leaf that misses one of those bits accepts a signature that verifies.

The cases from bit 16 on are in other bottom trees.
The verifier of sys-asm doesn't follow the spec there, so it rejects them even without that check.
The cases of [`index_check/verify`](../../index_check/verify/format.md) are the ones that only the check rejects at those bits.

`key_<letter>_past` has the first bit past the ones of a reserved leaf set, with other bits below it.

## What the cases don't cover

Every case verifies, so they don't have a rejection past the check of the leaf.
The fixed cases, in [`leaf0/verify`](../../leaf0/verify/format.md) and the two directories next to it, have those.
