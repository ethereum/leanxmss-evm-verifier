# Test format: leanXMSS verification, the comparison of the root

Check a signature of a 32-byte message under a public key.
Every case here has a public key with a root that the signature doesn't reach, and its output is `false`, or `null` for four inputs of another size.

The last step of a verification compares the root that the path reaches with the first 16 bytes of the public key.
A verifier that compares part of the root, that stops before the last level, or that takes a root of zeros for no root accepts one of these cases.

The format of a case, the kinds of key and where the cases come from are in [`valid/format.md`](../valid/format.md).

## Test case format

```yaml
input:
  public_key: Bytes32 -- the public key, whose first 16 bytes are the root
  message: Bytes32 -- the message
  signature: Bytes1556 -- the signature
output: bool -- whether the signature verifies, which is false in every case but the four below
```

The four cases with a signature of another size have the output `null`.

## Cases

There are 157 cases.
Most are a case of `valid` under a key with another root and the same parameter, so the digest is the codeword of that case and only the root rejects them.
`cases.json` names the case in `base`, and the name of a case ends with it.

The comparison doesn't depend on the leaf, so most families are at leaf 0, in `leaf_00000000`.
The families about the path are at three leaves: 0, `0x00000100` in `bit_08`, and `0xa5c37e19`.
The other two base leaves have bit 31 set, and `0x00000100` is there for a path whose high half is zeros and whose low half isn't.

| Family | Cases | The root of the key |
| --- | --- | --- |
| `zero_root` | 3 | Zeros, at the three base leaves |
| `zero_key` | 1 | Zeros, and the parameter too |
| `changed_bit` | 26 | The root of the base with one changed bit |
| `folded_halves` | 5 | The root of the base with the same change in each half, in each quarter or in each byte |
| `swapped_children` | 12 | The root that the path gives when one node has its two children in the other order |
| `value_on_the_way` | 99 | A value that the verification computes before the root |
| `swapped_halves_of_key` | 3 | The parameter of the base, with its root where the parameter goes |
| `refilled` | 3 | The root of the base, with a signature whose siblings were drawn again |
| `zero_root_early_exit` | 5 | Zeros, with an input that fails an earlier check |

### A root of zeros

`zero_root_<base>` has the signature of its base under a key whose root is zeros.
A verifier that takes zeros for a root that isn't set accepts it.

In `zero_key` the whole key is 32 zero bytes.
Its base is `parameter_zeros` of `valid`, which is built under a parameter of zeros, so its digest is a codeword under this key and only the root rejects it.
The case `zeros` of [`degenerate`](../degenerate/format.md) has a key of zeros too, and it stops at the codeword check.

### A changed bit

`root_byte_<i>_leaf_00000000` has bit `i mod 8` of byte `i` of the root changed, for the 16 bytes, so each byte and each place in a byte is there.
`root_first_bit_<base>` changes the high bit of the first byte and `root_last_bit_<base>` the low bit of the last one.
The other two base leaves have those two cases, with `root_byte_00` and `root_byte_15`, so they have the two bits at each end of the root.

A verifier that compares fewer than 16 bytes accepts one of these.

### The same change in two halves

A comparison can xor the two roots and then test the result in parts.
One that folds the halves of that difference together before the test accepts two roots that differ in the same way in both halves.

| Case | The bits of the root that change |
| --- | --- |
| `same_bit_in_both_halves` | The low bit of bytes 0 and 8 |
| `same_bytes_in_both_halves` | The same 8 bytes of bits in each half |
| `same_bit_in_four_quarters` | The low bit of bytes 0, 4, 8 and 12 |
| `same_bytes_in_four_quarters` | The same 4 bytes of bits in each quarter |
| `same_bit_in_every_byte` | The low bit of each of the 16 bytes |

### The two children of a node in the other order

The index says on which side each node of the path is.
`swapped_children_<level>_<base>` has the root that comes out when the node of that level has its two children in the other order, and the rest of the path as it is.
The levels are 1, 16, 17 and 32, where level 1 is the parent of the leaf.
A verifier that takes the wrong bit of the index at that level, or that hashes the two children in a fixed order, accepts it.

### A value on the way

A verification computes the leaf, and then one node for each of the 32 levels.
The cases have each value before the root as the root of the key:

- `leaf_hash_<base>`: the leaf.
- `node_<level>_<base>`: the node of each level from 1 to 31.
- `last_sibling_<base>`: the last sibling of the signature, which is the other child of the root.

A verifier that stops at the first value that is the key's root, or that folds fewer than 32 levels, accepts one of these.
Each level is a case of its own because a verifier with unrolled levels has the code of each one once.

### The halves of the key, and another path

`swapped_halves_<base>` has the two halves of the key in each other's place, for a verifier that takes the root from the wrong half.
The parameter is then the root of the base, so the digest changes and the case fails the codeword check too.

`under_old_root_<base>` is a `refilled` case of `valid` under the key that signed it before its siblings were drawn again.
The same signature verifies under the root that it reaches, and that is the case of `valid`.

### An input that fails an earlier check

A verifier can keep the root that it computes in a variable that starts at zero.
If it leaves a failed check by jumping to the comparison, it compares zero with the root of the key.
The five cases of `zero_root_early_exit` have a root of zeros with an input that stops early:

| Case | The input | Output |
| --- | --- | --- |
| `not_codeword` | `sum_132_leaf_00000000` of [`codeword`](../codeword/format.md), which reaches the root of its own key | `false` |
| `signature_0000_bytes` | No signature | `null` |
| `signature_1555_bytes` | `leaf_00000000` of `valid` without its last byte | `null` |
| `signature_1557_bytes` | The same with one more zero byte | `null` |
| `signature_2404_bytes` | A two-layer signature, under a key with its parameter | `null` |

## Which check rejects them

`cases.json` has `root` alone in `fails` for every case but eight.
The three of `swapped_halves_of_key` and `not_codeword` fail the codeword check and the root, and the four with another size fail the size.

## What the cases don't cover

They don't have every bit of the root changed, which a test can do with a case of `valid`.
