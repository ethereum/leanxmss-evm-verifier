# Test format: leanXMSS verification, a field of another size

Check a signature of a 32-byte message under a public key, where a field has another size.
The spec has no answer for these inputs, so their output is `null`, and a verifier has to reject them.

A verifier of the EVM reads its input from calldata, where the bytes past the end read as zeros.
One with no check of the size accepts a signature that lost zeros at its end.
One that reads the first 1556 bytes of a longer input accepts a signature with more bytes after it, when its check lets that size through: no check, `>=`, the low byte of the size, or the size of the two-layer scheme too.

One case has the three sizes right and the output `false`: the first 1556 bytes of a two-layer signature.

The format of a case, the kinds of key and where the cases come from are in [`valid/format.md`](../valid/format.md).

## Test case format

```yaml
input:
  public_key: Bytes -- the public key, of 32 bytes in all cases but two
  message: Bytes -- the message, of 32 bytes in all cases but two
  signature: Bytes -- the signature, of any size
output: null -- a field has another size
```

A public key is 32 bytes, a message 32 and a signature 1556.

## Cases

There are 22 cases.

| Family | Cases | What the case has |
| --- | --- | --- |
| `shorter` | 2 | A signature that verifies and ends with zeros, without its last byte in `without_last_byte`, of 1555 bytes, and without its last sibling in `without_last_sibling`, of 1540 |
| `longer` | 13 | A signature that verifies, with more bytes after it |
| `old_size` | 2 | A two-layer signature, of 2404 bytes, and its first 1556 bytes |
| `key_or_message` | 5 | A key or a message of 31 or of 33 bytes, and no signature |

### Shorter

The base of the two cases is `last_sibling_zeros` of `valid`, a built signature whose last 16 bytes are zeros.
A verifier that reads the missing bytes as zeros computes what it computes for the whole signature, and accepts.

### Longer

The base is `leaf_00000000` of `valid`.
`more_<n>_zeros` has `n` zero bytes after the signature, and `more_<n>_ones` has `n` bytes of `0xff`, for 1, 16, 32, 256, 848 and 1556 bytes.
`signature_twice` has the signature followed by itself.

Two of those sizes are for a check that is wrong in one way.
With 256 more bytes the size is 1812, which has the low byte of 1556, so a check of that byte alone lets it through.
With 848 more it is 2404, the size of a two-layer signature.
A verifier that still lets the old size through, and then verifies its first 1556 bytes as a signature of today, accepts it.

### The old size

The two-layer scheme had signatures of 2404 bytes.
`two_layer` is one that verified, with its key and its message: a proof of possession that leanVM signed before leanXMSS went back to one tree.
The leanVM of today can't sign it again, so it is kept in `xmss/fixtures/two_layer.json` of leanxmss-evm-verifier.
A verifier that still has a branch for the old size accepts it.

`two_layer_first_1556` has the first 1556 bytes of that signature.
The sizes are right, and its output is `false`: it fails the codeword check and misses the root.

### A key or a message of another size

The base is `leaf_00000000` of `valid`.
`key_31_bytes` and `message_31_bytes` have the field without its last byte, and `key_33_bytes` and `message_33_bytes` have it with one more zero byte.
`empty_signature` has the key and the message of the base and a signature of no bytes.

No case has a key of 31 bytes with a message of 33.
A verifier that takes the three fields in a row sees the right total size there.

## How a verifier gives the output

A verifier with typed arguments can't be given a key or a message of another size, so its tests skip those four cases.
A verifier that takes the bytes in a row has to reject them.

## What the cases don't cover

They don't have every size.
A test can try every size around the right one, and the right one plus 65,536, which a comparison of the two low bytes of the size takes for the right one.
A case with that signature would be 134 kB.
