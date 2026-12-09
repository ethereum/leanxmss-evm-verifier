# Test format: leanXMSS verification, a part in another place

Check a signature of a 36-byte message under a public key.
Every case here is a signature that verifies with a part moved to where it doesn't belong, and its output is `false`.

Every part of these signatures is a value that some hash of the scheme gives.
They are the changes that a forger would try: a chain value walked along its chain, two values in each other's place, parts of another signature of the same key.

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

There are 58 cases.
Each one is a change of a case of `valid`, which `cases.json` names in `base`, and its name ends with the name of that case.
The base leaves are 0, `0xffffffff` and `0xa5c37e19`.

### A chain value walked along its chain

A signature has the value of each chain at the position that its digit gives, from 0 to 3.
Anyone can hash a value forward to the later positions of its chain, and nobody but the signer can go back.
The 24 cases of `walked_chain` have one chain value replaced by another value of the same chain.

| Name | Cases | The chain value is replaced by |
| --- | --- | --- |
| `next_step_digit_<d>_<base>` | 9 | The next one of its chain, for the first chain whose digit is `d`, with `d` from 0 to 2 |
| `end_digit_<d>_<base>` | 6 | The end of its chain, for the first chain whose digit is `d`, with `d` 0 or 1. From digit 2 the next value is the end |
| `step_before_digit_<d>_<base>` | 9 | The one before it, for the first chain whose digit is `d`, with `d` from 1 to 3 |

The first two kinds change the `named` cases at the base leaves.
The third needs the values below the ones of the signature, so it changes the `from_starts` cases, which are built from the starts of their chains.

A verifier walks each chain from the digit of the digest to the end.
With a value from another position it ends somewhere else, the leaf differs, and the root rejects the signature.
A verifier that walks a chain by fewer or more steps at some digit accepts one of these.

### Two parts swapped

| Family | Cases | What is swapped |
| --- | --- | --- |
| `swapped_chain_values` | 9 | The values of two chains, in `chains_<a>_<b>_<base>`: 0 and 1, 0 and 71, 35 and 36 |
| `swapped_siblings` | 9 | The siblings of two levels, in `siblings_<a>_<b>_<base>`: 1 and 2, 16 and 17, 31 and 32 |

They change the `named` cases at the base leaves.
The chain index is in the address of each chain step, and the level in the address of each node, so the order of the values matters.

### Parts of two signatures of one key

The 16 cases of `two_signatures` move a part between two signatures of one key, at two leaves next to each other.
`<part>_of_<a>_in_<b>` is the signature of `b` with that part of `a`, and its base is `b`.

| Part | What the case has | Which check rejects it |
| --- | --- | --- |
| `path` | The 32 siblings of the other signature | The root |
| `chain_values` | The 72 chain values of the other signature | The root |
| `randomizer` | The randomizer of the other signature | The codeword check, and the root |
| `index` | The leaf index of the other signature | The codeword check, and the root |

There are two pairs, with the four parts in each direction:

- `range_00` and `range_01`, at leaves 0 and 1. Their paths differ in the first sibling only.
- `top_split_0` and `top_split_1`, at `0x7fffffff` and `0x80000000`. Their paths have no sibling in common.

[`full_key`](../full_key/format.md) has the same cases for two signatures under a full key.

## Which check rejects them

A chain value or a sibling isn't in the digest, so the cases that move one keep the digest of their base, and only the root rejects them.
The randomizer and the index of another signature give another digest, which fails the codeword check too.
`cases.json` has what each case fails, in `fails`.

## What the cases don't cover

They don't have every pair of chains or of levels.
A test can swap every two of the 105 values of 18 bytes of a case of `valid`, which needs no file.
