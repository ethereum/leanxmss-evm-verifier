# Test format: leanXMSS verification, the comparison of the root

Check a signature of a 36-byte message under a public key.
Every case here has a public key with a root that the signature doesn't reach, and its output is `false`, or `null` for three inputs of another size.

The last step of a verification compares the root that the path reaches with the first 18 bytes of the public key.
A verifier that compares part of the root, that stops before the last level, or that takes a root of zeros for no root accepts one of these cases.

The format of a case, the kinds of key and where the cases come from are in [`valid/format.md`](../valid/format.md).

## Test case format

```yaml
input:
  public_key: Bytes36 -- the public key, whose first 18 bytes are the root
  message: Bytes36 -- the message
  signature: Bytes1894 -- the signature
output: bool -- whether the signature verifies, which is false in every case but the three below
```

The three cases with a signature of another size have the output `null`.

## How the root-only cases are built

The message digest `D = Keccak(R ‖ P ‖ root ‖ M' ‖ BE_32(e))` binds `root`.
Replacing `root` in a valid signature therefore changes `D` and fails the codeword check as well.
To test the root comparison alone, every root-only case is built from a distinct `OneTimeKey` whose chain starts and path reach `reached_root`, while the public key carries the target `wrong_root` and the randomizer is searched for a codeword under `wrong_root`.
Each chain is opened at its digit of that codeword, so verification passes the codeword check, reaches `reached_root`, and fails `root` alone.

## Cases

There are 158 cases.

The comparison doesn't depend on the leaf, so most families are at leaf 0.
The families about the path are at three leaves: 0 (`leaf_00000000`), `0x00000100` (`bit_08`), and `0xa5c37e19` (`leaf_a5c37e19`).

| Family | Cases | The root of the key |
| --- | --- | --- |
| `zero_root` | 3 | 18 zero bytes, at the three base leaves |
| `zero_key` | 1 | 18 zero bytes, and 18 zero bytes for the parameter too (36 zero bytes total) |
| `changed_bit` | 28 | The reached root with one changed bit |
| `folded_halves` | 5 | The reached root with the same change in both 9-byte halves, in all six 3-byte sixths, or in every byte |
| `swapped_children` | 12 | The root that the path gives when one node has its two children in the other order |
| `value_on_the_way` | 99 | A value that the verification computes before the root |
| `swapped_halves_of_key` | 3 | The parameter of the base, with its root where the parameter goes |
| `refilled` | 3 | The root reached by an older path, with a signature carrying fresh siblings |
| `zero_root_early_exit` | 4 | Zeros, with an input that fails an earlier check |

### A root of zeros

`zero_root_<base>` has a key whose root is 18 zero bytes and a codeword-passing signature whose path reaches a non-zero root.
A verifier that takes zeros for a root that isn't set accepts it.

In `zero_key` the whole key is 36 zero bytes, with a codeword under that key so only the root rejects it.
The case `zeros` of [`degenerate`](../degenerate/format.md) has a key of zeros too, and stops at the codeword check.

### A changed bit

`root_byte_<i>_leaf_00000000` has bit `i mod 8` of byte `i` of the root changed, for all 18 bytes.
`root_first_bit_<base>` changes the high bit of byte 0 and `root_last_bit_<base>` the low bit of byte 17.
The other two base leaves also have `root_byte_00` and `root_byte_17`, covering both end bits at each end of the root.

A verifier that compares fewer than 18 bytes accepts one of these.

### The same change in halves or sixths

A comparison can xor the two 18-byte roots and fold the difference before testing it.
Because 18 factors into an even number of equal slices as `2 * 9`, `6 * 3` and `18 * 1`:

| Case | The bits of the root that change |
| --- | --- |
| `same_bit_in_both_halves` | The low bit of bytes 0 and 9 |
| `same_bytes_in_both_halves` | The same 9 non-zero bytes in each half |
| `same_bit_in_six_sixths` | The low bit of bytes 0, 3, 6, 9, 12 and 15 |
| `same_bytes_in_six_sixths` | The same 3 non-zero bytes in each sixth |
| `same_bit_in_every_byte` | The low bit of each of the 18 bytes |

### The two children of a node in the other order

`swapped_children_<level>_<base>` has the root that comes out when the node of that level has its two children in the other order, for levels 1, 16, 17 and 32.
A verifier that takes the wrong bit of the index at that level, or hashes children in a fixed order, accepts it.

### A value on the way

A verification computes the leaf, and then one node for each of the 32 levels.
The cases set `pk.root` to each intermediate value:

- `leaf_hash_<base>`: the leaf.
- `node_<level>_<base>`: the node of each level from 1 to 31.
- `last_sibling_<base>`: the last sibling of the signature, which is the other child of the root.

A verifier that stops at the first value that equals the key's root, or folds fewer than 32 levels, accepts one of these.

### The halves of the key, and another path

`swapped_halves_<base>` swaps the two 18-byte halves of a valid key directly, for a verifier that reads the root from the second half and the parameter from the first.
Because the digest hashes both halves in order, it fails the codeword check as well.

`under_old_root_siblings_filled_again_<base>` carries a fresh path under the root of an older path of the same `OneTimeKey`, failing `root` alone.

### An input that fails an earlier check

A verifier can keep the root that it computes in a variable that starts at zero.
If it leaves a failed check by jumping to the comparison, it compares zero with the root of the key.
The four cases of `zero_root_early_exit` have a root of zeros with an input that stops early:

| Case | The input | Output |
| --- | --- | --- |
| `not_codeword` | Built under a zero root with digit sum 146 | `false` |
| `signature_0000_bytes` | No signature | `null` |
| `signature_1893_bytes` | `leaf_00000000` of `valid` without its last byte | `null` |
| `signature_1895_bytes` | The same with one more zero byte | `null` |

## Which check rejects them

`cases.json` has `root` alone in `fails` for every case except seven:
the three of `swapped_halves_of_key` and `not_codeword` fail `codeword` and `root`, and the three with another size fail `size`.

## What the cases don't cover

They don't have every bit of the root changed, which a test can do with a case of `valid`.
