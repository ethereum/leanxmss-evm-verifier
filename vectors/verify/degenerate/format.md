# Test format: leanXMSS verification, one byte repeated

Check a signature of a 36-byte message under a public key.
The two cases here have a key, a message and a signature of the same byte, and their output is `false`.

The format of a case and where the cases come from are in [`valid/format.md`](../valid/format.md).

## Test case format

```yaml
input:
  public_key: Bytes36 -- the public key
  message: Bytes36 -- the message
  signature: Bytes1894 -- the signature
output: bool -- whether the signature verifies, which is false in both cases
```

## Cases

The family is `same_byte`.

| Case | Every byte | Leaf |
| --- | --- | --- |
| `zeros` | `0x00` | 0 |
| `ones` | `0xff` | `0xffffffff` |

Neither digest is a codeword, since the digits of a codeword sum to 147.
So both cases fail the codeword check, and neither reaches the root of its key.

## What the cases don't cover

They don't say anything about a verifier that takes a key of zeros for no key, since they stop at the codeword check.
`zero_key` of [`root`](../root/format.md) has a key of zeros with a digest that is a codeword.
`unusual_bytes` of [`valid`](../valid/format.md) has signatures with zeros or `0xff` in each part that do verify.
