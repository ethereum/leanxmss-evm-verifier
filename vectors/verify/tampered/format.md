# Test format: leanXMSS verification, a changed part

Check a signature of a 36-byte message under a public key.
Every case here is a signature that verifies with a change to one part of the input, and its output is `false`.

A verifier that leaves a part out of a hash, or that reads only some of its bytes, accepts one of these cases.

The format of a case, the kinds of key and where the cases come from are in [`valid/format.md`](../valid/format.md).

## Test case format

```yaml
input:
  public_key: Bytes36 -- the public key
  message: Bytes36 -- the message
  signature: Bytes1894 -- the signature
output: bool -- whether the signature verifies, which is false in every case
```

## Cases

There are 147 cases, 49 at each of the three base leaves: 0, `0xffffffff` and `0xa5c37e19`.
Each one is a change of the `named` case of `valid` at its leaf, which `cases.json` names in `base`, and its name ends with the name of that case.

A case with one changed bit is named after the part and after the end of the part where the bit is.
`first_byte` is the low bit of the first byte of the part, and `last_byte` the high bit of its last byte.
A verifier that reads a part one byte short, at either end, misses one of the two.

| Family | Cases at a leaf | What changes |
| --- | --- | --- |
| `randomizer_bit` | 2 | A bit of the 18-byte randomizer, in `randomizer_first_byte` and `randomizer_last_byte` |
| `message_bit` | 2 | A bit of the 36-byte message, in `message_first_byte` and `message_last_byte` |
| `parameter_bit` | 2 | A bit of the 18-byte public parameter, the second half of the key, in `parameter_first_byte` and `parameter_last_byte` |
| `other_codeword` | 1 | The randomizer is the next one whose digest is a codeword too |
| `chain_value_bit` | 24 | A bit of the value of chain `i`, in `chain_<i>_first_byte` and `chain_<i>_last_byte`, for chains 0, 1, 3, 4, 35, 36, 63, 64, 67, 68, 70 and 71 |
| `sibling_bit` | 15 | A bit of the sibling of level `l`, in `sibling_<l>_first_byte` and `sibling_<l>_last_byte`, for levels 1, 2, 15, 16, 17, 31 and 32. And the last sibling at 18 zero bytes, in `last_sibling_zeros` |
| `other_key` | 2 | The key is the one of another seed over the same leaf, in `other_seed`, and the one of the same seed over two leaves, in `other_range` |
| `other_message` | 1 | Another 36-byte message |

Level 1 is the sibling of the leaf, and level 32 the sibling under the root.
The selected chains cover the start, the first digest-byte boundary (3/4), the middle (35/36), the 64-chain boundary (63/64), the last digest-byte boundary (67/68), and the end (70/71).

## Which check rejects them

The digest hashes the randomizer, the parameter, the root, the framing, the message and the leaf index.
A change to any of them gives another digest, which is a codeword about once in 130,000.
So the cases of `randomizer_bit`, `message_bit`, `parameter_bit`, `other_key` and `other_message` fail the codeword check, and they miss the root too.

The chain values and the siblings aren't in the digest.
The cases of `chain_value_bit` and `sibling_bit` have the digest of their base, a codeword, and only the root rejects them.
A verifier with no comparison of the root accepts them.

`other_codeword` has another digest that is a codeword again.
The chain values are the ones for the digits of the first digest, so walking them by the digits of the second one misses the root.
It is the case for a verifier that takes the digits from somewhere else than the digest it checked.

`cases.json` has what each case fails, in `fails`.

## What the cases don't cover

They change one bit at each end of a part.
A test can change every bit of a case of `valid`, which needs no file.
