# Test format: leanXMSS verification, one byte repeated

Check a signature of a 32-byte message under a public key.
The two cases here have a key, a message and a signature of the same byte, and their output is `false`.

The format of a case and where the cases come from are in [`valid/format.md`](../valid/format.md).

## Test case format

```yaml
input:
  public_key: Bytes32 -- the public key
  message: Bytes32 -- the message
  signature: Bytes1556 -- the signature
output: bool -- whether the signature verifies, which is false in both cases
```

## Cases

The family is `same_byte`.

| Case | Every byte | Leaf | Digit sum |
| --- | --- | --- | --- |
| `zeros` | `0x00` | 0 | 105 |
| `ones` | `0xff` | `0xffffffff` | 88 |

Neither digest is a codeword, since the digits of a codeword sum to 133.
So both cases fail the codeword check, and neither reaches the root of its key.

## What the cases don't cover

They don't say anything about a verifier that takes a key of zeros for no key, since they stop at the codeword check.
`zero_key` of [`root`](../root/format.md) has a key of zeros with a digest that is a codeword.
`unusual_bytes` of [`valid`](../valid/format.md) has signatures that verify with a field of zeros or of `0xff`.
