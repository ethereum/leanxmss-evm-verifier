# leanxmss-evm-verifier

A leanXMSS signature verifier for the EVM, written in Solidity, and test vectors of leanXMSS
verification.

A request to register a post-quantum key carries a leanXMSS signature, as a proof of possession
of the key. The registration contracts of validators and builders, which implement
[EIP-8483](https://github.com/ethereum/EIPs/pull/12609) in
[ethereum/sys-asm](https://github.com/ethereum/sys-asm), verify it themselves. Both include
`src/common/leanxmss.eas`, a verifier written in geas, and accept a proof at leaf 0 of the key
and at no other. This repository has what that verifier and those contracts are tested with:

- The test vectors that sys-asm copies: leanVM's 12 cases, 742 more that are written here, and
  proofs of possession.
- `LeanXmss`, a Solidity verifier, and the verifier with loops that it is checked against. Both
  give the output of every case.
- Tests that run the bytecode of the verifier of sys-asm on the same cases, and on signatures
  that the tests build.
- A script that registers keys in both contracts on a live devnet, with proofs of possession
  that leanVM signs.

leanXMSS is specified in [leanVM](https://github.com/leanEthereum/leanVM). This repository
follows the release in [`vectors/leanvm/RELEASE`](vectors/leanvm/RELEASE), where the scheme is
one XMSS tree of height 32, with a public key of 32 bytes and a signature of 1556.

sys-asm and the genesis generator of the devnets still have the scheme of the release before:
two layers of trees of height 16, with a signature of 2404 bytes. Until they have the new one,
the tests of sys-asm's bytecode are skipped here, and so are the registrations on a devnet on a
pull request. [`contracts/test/sys-asm/PENDING`](contracts/test/sys-asm/PENDING) and
[`devnet/PENDING`](devnet/PENDING) say what each one waits for.

| Directory | Contents |
| --- | --- |
| [`vectors/`](vectors/) | The test vectors: the cases, the proofs of possession, and the README that says what each one is and what they don't cover. It needs nothing else of the repository, so it can be copied alone. |
| [`contracts/`](contracts/) | Foundry project: the Solidity verifiers, their tests, and the tests of the verifier of sys-asm. |
| [`xmss/`](xmss/) | leanXMSS, the signature scheme of the proofs of possession. This directory says which leanVM release is followed here, defines the proof-of-possession format, and has the generator that writes the vectors. |
| [`devnet/`](devnet/) | The script that starts a devnet with Kurtosis and registers keys on it, before the fork that reads the registrations. |
