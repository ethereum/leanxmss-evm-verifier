# Test format: leanXMSS verification, digests that aren't codewords

Check a signature of a 36-byte message under a public key.
Every case here passes every check but the one of the codeword, and its output is `false`.

A digest has 72 digits of 2 bits each (MSB-first, FIPS 205 `base_2b`), and it is a codeword when they sum to 147 (`0x93`, max 216).
A verifier with a wrong check of the sum accepts one of these cases: `>=` in place of `==`, another target, a sum that leaves out a bit.

The format of a case, the kinds of key and where the cases come from are in [`valid/format.md`](../valid/format.md).

## Test case format

```yaml
input:
  public_key: Bytes36 -- the public key
  message: Bytes36 -- the message
  signature: Bytes1894 -- the signature, whose digest isn't a codeword
output: bool -- whether the signature verifies, which is false in every case
```

## How the cases are built

They have no secret key, and `cases.json` has `built` as the kind of their key.
Each case is built from `OneTimeKey` chain starts and drawn siblings, which fix `pk.root` first.
The randomizer is searched under that `pk.root` until the digest has the target digit sum, and each chain is opened at its digit of that digest.
Walking every chain to its end and folding the path reaches `pk.root`, so the codeword check is the only one that rejects the signature, and `cases.json` has `codeword` alone in `fails` for each one.

## Cases

There are 22 cases.
`sum_<s>_leaf_<leaf>` has a digest whose digits sum to `s`, at that leaf.

| Family | Sums | Leaves | The mistake that it shows |
| --- | --- | --- | --- |
| `off_by_one` | 146, 148 | the three base leaves | `>=` or `<=` in place of `==`, or a target off by one. 146 also flips bit 0 |
| `bit_of_sum` | 145, 151, 155, 131 | 0 and `0xa5c37e19` | A bit of the sum ignored: 147 with bit 1, 2, 3 or 4 changed. 131 is also 147 modulo 16 |
| `low_bits_of_sum` | 83, 115 | 0 and `0xa5c37e19` | The sum compared on its low bits: 147 modulo 64 and 32 (modulo 16 is 131 above) |
| `steps` | 69 | 0 and `0xa5c37e19` | The chain steps summed in place of the digits. A codeword has 69 steps, `3 * 72 - 147` |
| `wrong_constant` | 93 | 0 and `0xa5c37e19` | 147 is `0x93`, so this is the constant with its hex digits read as decimal |

The base leaves are 0, `0xffffffff` and `0xa5c37e19`.
The sums next to 147 are at all three.
The others are at two of them, since rare sums take millions of randomizers: 155 takes about 7.5 million.

## What the cases don't cover

- Bits 5 to 7 of the sum. A check that ignores bit 5 accepts 179, bit 6 accepts 211 and bit 7 accepts 19, none of which a search finds.
- A digest with all its digits at one value.
- Every digit that a sum can leave out, or count twice. A check that leaves out digit `i` accepts a sum of 148 when that digit is 1, and a sum of 149 when it is 2.
- A digest that isn't a codeword under a key that a signer made. leanVM's two `digit_sum` cases, in [`leanvm/`](../../leanvm/xmss/verify/format.md), are such signatures.

A test of the codeword check by itself, on any 18 bytes, covers the first three.
