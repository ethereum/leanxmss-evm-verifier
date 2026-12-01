# leanxmss-evm-verifier

A leanXMSS signature verifier for the EVM, written in Solidity, and test vectors of leanXMSS
verification.

A request to register a post-quantum key carries a leanXMSS signature, as a proof of possession
of the key. The registration contracts of validators and builders, which implement
[EIP-8483](https://github.com/ethereum/EIPs/pull/12609) in
[ethereum/sys-asm](https://github.com/ethereum/sys-asm), verify it themselves. Both include
`src/common/leanxmss.eas`, a verifier written in geas that only verifies at leaf 0, which is the
leaf of a proof of possession. This repository has what that verifier is tested with:

- `LeanXmss`, a Solidity verifier for any leaf index, and the verifier with loops that it is
  checked against.
- The test vectors that sys-asm copies: EthLib's `verify` cases, more cases at leaf 0 and proofs
  of possession.
- Tests that run the bytecode of the verifier of sys-asm against the one with loops, on random
  signatures.

It also has `PQProofOfPossession`, a contract that checks a proof of possession with `LeanXmss`.
Nothing deploys or calls it.

| Directory | Contents |
| --- | --- |
| [`contracts/`](contracts/) | Foundry project: the Solidity verifiers and `PQProofOfPossession`, their tests, the tests of the verifier of sys-asm, bytecode export. Released bytecode docs live here. |
| [`xmss/`](xmss/) | leanXMSS, the signature scheme of the proofs of possession. EthLib specifies it. This directory says which EthLib commit is followed here, defines the proof-of-possession format, and has the generator for the contract test vectors. |

## Releases

Releases are managed by [release-please](https://github.com/googleapis/release-please) and
cover `contracts/` only: commits that touch nothing in it do not produce a release.

Commits on `main` must follow [Conventional Commits](https://www.conventionalcommits.org/)
(`feat:`, `fix:`, `feat!:` …). release-please keeps a release PR open with the next version
and changelog; merging it tags the release (`vX.Y.Z`), after which CI compiles the contracts
and attaches the bytecode assets described in [`contracts/README.md`](contracts/README.md).
