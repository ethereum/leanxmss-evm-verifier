# leanxmss-evm-verifier

A leanXMSS signature verifier for the EVM, written in Solidity, and test vectors of leanXMSS
verification.

A request to register a post-quantum key carries a leanXMSS signature, as a proof of possession
of the key. The registration contracts of validators and builders, which implement
[EIP-8483](https://github.com/ethereum/EIPs/pull/12609) in
[ethereum/sys-asm](https://github.com/ethereum/sys-asm), verify it themselves. Both include
`src/common/leanxmss.eas`, a verifier written in geas that only verifies at the reserved leaves of
a key, which are its first ones and include the leaf of a proof of possession. This repository
has what that verifier is tested with:

- `LeanXmss`, a Solidity verifier for any leaf index, and the verifier with loops that it is
  checked against.
- The test vectors that sys-asm copies: leanVM's `verify` cases, more cases at the reserved leaves
  and past them, and proofs of possession.
- Tests that run the bytecode of the verifier of sys-asm against the one with loops, on random
  signatures.
- A script that registers keys in both contracts on a live devnet, with proofs of possession
  that leanVM signs.

| Directory | Contents |
| --- | --- |
| [`contracts/`](contracts/) | Foundry project: the Solidity verifiers, their tests, and the tests of the verifier of sys-asm. |
| [`xmss/`](xmss/) | leanXMSS, the signature scheme of the proofs of possession. leanVM specifies it. This directory says which leanVM commit is followed here, defines the proof-of-possession format, and has the generator of the proofs of possession that the tests use. |
| [`devnet/`](devnet/) | The script that starts a devnet with Kurtosis and registers keys on it, before the fork that reads the registrations. |
