# Test format: leanXMSS verification, on leanVM's cases

Check a signature of a 36-byte message under a public key.

The cases are leanVM's, in another format.
leanVM tests its leanXMSS on two files, which are next to this directory as leanVM has them:

- [`known_answer.hex`](../known_answer.hex) has a public key and a signature that verifies, one per line.
- [`known_answer_rejects.hex`](../known_answer_rejects.hex) has 11 cases that don't verify, one per line: a name, a public key, a message and a signature.

`xmss/sync-vectors.sh` of leanxmss-evm-verifier copies the two files from leanVM at the release in [`RELEASE`](../../RELEASE), and writes one case here for each of the 12 signatures.
With `--check` it fails unless the files and the cases are the ones it would write, and CI runs that.

## Test case format

```yaml
input:
  public_key: Bytes36 -- the public key
  message: Bytes36 -- the message
  signature: Bytes1894 -- the signature, which carries its leaf index
output: bool -- whether the signature verifies
```

All bytes are hex strings prefixed with `0x`.

A file has the three fields in this order, with each value in single quotes, and a newline after the output.
The loaders in leanxmss-evm-verifier and in sys-asm split a file on its quotes, so they depend on this.

## Cases

`verify_valid` is the known answer, which verifies.
Its key is the one that the spec gives for the seed `S[i] = 37i + 11`, over the 2^32 leaves, and its signature is at the leaf `0xa5c37e19`.
`known_answer.hex` doesn't have the message.
It is `m[i] = 7i + 3`, as leanVM's test builds it, and the script fails unless every reject that keeps the message has that one.

`verify_reject_<name>` is the reject of that name, and its output is `false`.
Each one is the known answer with a change:

| Name | What changes |
| --- | --- |
| `leaf_index`, `randomizer`, `first_chain_value`, `last_chain_value`, `first_path_node`, `last_path_node` | one byte of that part of the signature |
| `root`, `public_param` | one byte of that half of the public key |
| `message` | one byte of the message |
| `digit_sum_146`, `digit_sum_148` | the randomizer and the chain values |

In the two `digit_sum` cases the digest isn't a codeword.
Its 72 digits sum to 146 and to 148, and the digits of a codeword sum to 147.
The chain values are the key's at the digits of that digest, so the leaf, the path and the root don't change.
The check of the sum is then the only one that rejects the signature.

leanVM made those two with the secret key, so its test key is opened at three digests at that leaf.
The key is a test key, and its seed is public.
