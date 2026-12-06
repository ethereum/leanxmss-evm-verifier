# Test format: leanXMSS verification, another leaf index

Check a signature of a 32-byte message under a public key.
Every case here is a signature that verifies with another leaf index, and its output is `false`.

The leaf index is the first 4 bytes of a signature, little-endian.
It is in the address of every hash of a verification: the digest, each chain step, the leaf and each node of the path.
A verifier that ignores a bit of it, or that reads its bytes in another order, accepts one of these cases.

The format of a case, the kinds of key and where the cases come from are in [`valid/format.md`](../valid/format.md).

## Test case format

```yaml
input:
  public_key: Bytes32 -- the public key
  message: Bytes32 -- the message
  signature: Bytes1556 -- the signature, with a changed leaf index
output: bool -- whether the signature verifies, which is false in every case
```

## Cases

There are 97 cases.
Each one is a change of a case of `valid`, which `cases.json` names in `base`, and it differs from it in the index only.

| Family | Cases | What changes |
| --- | --- | --- |
| `changed_bit` | 96 | Bit `k` of the index, in `bit_<k>_<base>`, for the 32 bits at each of the three base leaves |
| `reversed_bytes` | 1 | The four bytes of the index are in the other order, in `reversed_leaf_01020304`. The index becomes `0x04030201` |

The base leaves are 0, `0xffffffff` and `0xa5c37e19`, so each bit is changed from 0 to 1 and from 1 to 0.

## Which check rejects them

The index is hashed into the digest, so the digest changes with it.
A digest is a codeword about once in 140,000, so every case here fails the codeword check, and it misses the root too.
`cases.json` has both checks in `fails` for each one.

A verifier that ignores a bit of the index in every hash accepts one of these cases.
One that ignores it in some of the hashes only, such as the address of a node, rejects them as a correct verifier does.
The cases of [`valid`](../valid/format.md) that have the bit set show it, at the leaves `2^k` and at all ones but bit `k`: it rejects them.

## What the cases don't cover

They don't have a changed index whose digest is a codeword again, which only the root would reject.
No search finds one in a reasonable time for a chosen bit.
