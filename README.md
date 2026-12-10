# leanxmss-evm-verifier

A leanXMSS signature verifier for the EVM, written in Solidity, and test vectors of leanXMSS
verification.

A request to register a post-quantum key carries a leanXMSS signature, as a proof of possession
of the key. The registration contracts of validators and builders, which implement
[EIP-8483](https://github.com/ethereum/EIPs/pull/12609) in
[ethereum/sys-asm](https://github.com/ethereum/sys-asm), verify it themselves. Both include
`src/common/leanxmss.eas`, a verifier written in geas, and accept a proof at leaf 0 of the key
and at no other. This repository has what that verifier and those contracts are tested with:

- The test vectors that sys-asm copies: leanVM's 12 cases, 744 more that are written here, and
  proofs of possession.
- `LeanXmss`, a Solidity verifier, and the verifier with loops that it is checked against. Both
  give the output of every case.
- Tests that run the bytecode of the verifier of sys-asm on the same cases, and on signatures
  that the tests build.
- A script that registers keys in both contracts on a live devnet, with proofs of possession
  that leanVM signs.

leanXMSS is specified in [leanVM](https://github.com/leanEthereum/leanVM). This repository
follows the release in [`vectors/leanvm/RELEASE`](vectors/leanvm/RELEASE), where the scheme is
one XMSS tree of height 32, with a public key of 36 bytes, a message of 36 and a signature of
1894.

The bytecode of sys-asm that is tested here is the one of the commit in
[`contracts/test/sys-asm/COMMIT`](contracts/test/sys-asm/COMMIT). The last release of the
genesis generator of the devnets still has the contracts of the scheme before, with two layers
of trees of height 16 and a signature of 2404 bytes. So the registrations on a devnet build
the generator from the commit of
[ethereum-genesis-generator#353](https://github.com/ethpandaops/ethereum-genesis-generator/pull/353)
that [`devnet/registrations.sh`](devnet/registrations.sh) names, which has the new ones.

| Directory | Contents |
| --- | --- |
| [`vectors/`](vectors/) | The test vectors: the cases, the proofs of possession, and the README that says what each one is and what they don't cover. It needs nothing else of the repository, so it can be copied alone. |
| [`contracts/`](contracts/) | Foundry project: the Solidity verifiers, their tests, and the tests of the verifier of sys-asm. |
| [`xmss/`](xmss/) | leanXMSS, the signature scheme of the proofs of possession. This directory says which leanVM release is followed here, defines the proof-of-possession format, and has the generator that writes the vectors. |
| [`devnet/`](devnet/) | The script that starts a devnet with Kurtosis and registers keys on it, before the fork that reads the registrations. |
