# Test format: leanXMSS verification, a field of another size

Check a signature of a 36-byte message under a public key, where a field has another size.
The spec has no answer for these inputs, so their output is `null`, and a verifier has to reject them.

A verifier of the EVM reads its input from calldata, where the bytes past the end read as zeros.
One with no check of the size accepts a signature that lost zeros at its end.
One that reads the first 1894 bytes of a longer input accepts a signature with more bytes after it, when its check lets that size through: no check, `>=`, or comparing only the low byte of the size.

The format of a case, the kinds of key and where the cases come from are in [`valid/format.md`](../valid/format.md).

## Test case format

```yaml
input:
  public_key: Bytes -- the public key, of 36 bytes in all cases but three
  message: Bytes -- the message, of 36 bytes in all cases but three
  signature: Bytes -- the signature, of any size
output: null -- a field has another size
```

A public key is 36 bytes, a message 36 and a signature 1894.

## Cases

There are 20 cases.

| Family | Cases | What the case has |
| --- | --- | --- |
| `shorter` | 2 | A signature that verifies and ends with zeros, without its last byte in `without_last_byte` (1893 bytes), and without its last sibling in `without_last_sibling` (1876 bytes) |
| `longer` | 11 | A signature that verifies, with more bytes after it |
| `key_or_message` | 7 | A key or a message of 32, 35 or 37 bytes, and an empty signature |

### Shorter

The base of the two cases is `last_sibling_zeros` of `valid`, a built signature whose last 18 bytes are zeros.
A verifier that reads the missing bytes as zeros computes what it computes for the whole signature, and accepts.

### Longer

The base is `leaf_00000000` of `valid`.
`more_<n>_zeros` has `n` zero bytes after the signature, and `more_<n>_ones` has `n` bytes of `0xff`, for 1, 18, 32, 256 and 1894 bytes.
`signature_twice` has the signature followed by itself (3788 bytes).

With 256 more bytes the size is 2150, which has the low byte of 1894, so a check of that byte alone lets it through.

### A key or a message of another size

The base is `leaf_00000000` of `valid`.
`key_35_bytes` and `message_35_bytes` drop the last byte, `key_37_bytes` and `message_37_bytes` append one zero byte, and `key_32_bytes` and `message_32_bytes` truncate to the old 32-byte length.
`empty_signature` has the key and the message of the base and a signature of no bytes.

No case has a key of 35 bytes with a message of 37.
A verifier that takes the three fields in a row sees the right total size there.

## What the cases don't cover

They don't have every size.
A test can try every size around the right one, and the right one plus 65,536, which a comparison of the two low bytes of the size takes for the right one.
A case with that signature would be 135 kB.
