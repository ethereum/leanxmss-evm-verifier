# Test format: leanXMSS verification, digests that aren't codewords

Check a signature of a 32-byte message under a public key.
Every case here passes every check but the one of the codeword, and its output is `false`.

A digest has 64 digits of 2 bits each, and it is a codeword when they sum to 133.
A verifier with a wrong check of the sum accepts one of these cases: `>=` in place of `==`, another target, a sum that leaves out a bit.

The format of a case, the kinds of key and where the cases come from are in [`valid/format.md`](../valid/format.md).

## Test case format

```yaml
input:
  public_key: Bytes32 -- the public key
  message: Bytes32 -- the message
  signature: Bytes1556 -- the signature, whose digest isn't a codeword
output: bool -- whether the signature verifies, which is false in every case
```

## How the cases are built

They have no secret key, and `cases.json` has `built` as the kind of their key.
The chain values and the siblings are drawn.
The randomizer is searched for: from a drawn one on, it is the first whose digest has the digit sum of the case.
The public key has the root that the signature reaches when each chain is walked from the digit of that digest.

So the check of the sum is the only one that rejects a case, and `cases.json` has `codeword` alone in `fails` for each one.
A verifier that stops at the first check that fails and one that runs them all give the same answer.

## Cases

There are 26 cases.
`sum_<s>_leaf_<leaf>` has a digest whose digits sum to `s`, at that leaf.

| Family | Sums | Leaves | The mistake that it shows |
| --- | --- | --- | --- |
| `off_by_one` | 132, 134 | the three base leaves | `>=` or `<=` in place of `==`, or a target off by one |
| `bit_of_sum` | 135, 129, 141 | 0 and `0xa5c37e19` | A bit of the sum ignored: 133 with bit 1, bit 2 or bit 3 changed. Bit 0 is 132 |
| `low_bits_of_sum` | 69, 101, 117 | 0 and `0xa5c37e19` | The sum compared on its low bits: 133 modulo 64, 32 and 16 |
| `old_target` | 106 | 0 and `0xa5c37e19` | The target of the two-layer scheme |
| `steps` | 59 | 0 and `0xa5c37e19` | The chain steps summed in place of the digits. A codeword has 59 steps, `3 * 64 - 133` |
| `wrong_constant` | 85 | 0 and `0xa5c37e19` | 133 is `0x85`, so this is the constant with its hex digits read as decimal |

`old_target` also has `old_codeword_leaf_<leaf>` at the two leaves.
Its digest was a codeword in the two-layer scheme: the last 6 digits are zero and the first 58 sum to 106.

The base leaves are 0, `0xffffffff` and `0xa5c37e19`.
The sums next to 133 are at the three.
The others are at two of them, since a rare sum takes millions of randomizers: 141 takes about 11 million.

## What the cases don't cover

- Bits 4 to 7 of the sum. A check that ignores bit 7 accepts a sum of 5, and one that ignores bit 5 a sum of 165, and no search finds either digest. Bit 4 needs a sum of 149, which is about 2^31 randomizers. Bit 6 needs 197, and no digest sums to more than 192.
- A digest with all its digits at one value.
- Every digit that a sum can leave out, or count twice. A check that leaves out digit `i` accepts a sum of 134 when that digit is 1, and a sum of 135 when it is 2. The cases with those sums show it for most of the 64 digits, and not for all of them.
- A digest that isn't a codeword under a key that a signer made. leanVM's two `digit_sum` cases, in [`leanvm/`](../../leanvm/xmss/verify/format.md), are such signatures.

A test of the codeword check by itself, on any 16 bytes, covers the first three.
