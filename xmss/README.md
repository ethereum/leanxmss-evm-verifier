# leanXMSS

Registration proofs of possession are leanXMSS signatures. The spec is EthLib's
[`EthLib/Cryptography/Xmss`](https://github.com/ethereum/EthLib/tree/master/EthLib/Cryptography/Xmss),
a Lean implementation of the note "leanXMSS for Ethereum PQ-Consensus" in leanVM's
[`doc/lean_xmss`](https://github.com/leanEthereum/leanVM/tree/main/doc/lean_xmss).

This repository follows EthLib at the commit in
[`contracts/test/vectors/ethlib/COMMIT`](../contracts/test/vectors/ethlib/COMMIT). The Solidity
verifier (`contracts/src/LeanXmss.sol`) must match the spec at that commit byte for byte.

| | |
| --- | --- |
| Public key | 32 bytes: root (16) ‖ public parameter (16) |
| Signature | 2,404 bytes: leaf index (u32 little-endian) ‖ bottom layer (1,200) ‖ top layer (1,200) |
| Leaf indices | 2³², each a one-time key |
| Verification | 172 Keccak-256 calls |

## Registration proof of possession

EthLib doesn't define this part, so it is specified here.

A proof of possession is a signature at leaf index 0 of

```
M = K(DOMAIN ‖ chain_id (32) ‖ bls_pubkey (48) ‖ xmss_pubkey (32))
```

with `K` Keccak-256, `DOMAIN = K("leanXMSS registration proof of possession v1")` and the chain
ID a big-endian word. A leanXMSS signature carries its leaf index, and the registration contracts
reject a signature at any other leaf.

Leaf 0 is [EIP-8450](https://eips.ethereum.org/EIPS/eip-8450)'s `PQ_POSSESSION_XMSS_INDEX`,
the leaf it reserves for proofs of possession. EIP-8450 signs an SSZ signing root instead of `M`,
under a domain derived from the network's genesis, and leaf 0 can't sign both, so `M` is
proposed as EIP-8450's possession message. A contract can compute `M` with one Keccak call and
reads the chain ID at runtime, so one bytecode serves every network.

A leaf is a one-time key: once it signs two different messages, anyone can forge a signature at
it (issue #2). Leaf 0 MUST sign only the key's proof of possession, so a key is registered for one
BLS key on one chain. Registering it again there signs the same `M`, which is safe. `M` binds
neither the role nor a contract address: a validator and a builder that share a BLS key sign the
same message, as in EIP-8450, and one proof registers the key for both.

## Vectors

| Path | Contents | Written by |
| --- | --- | --- |
| `contracts/test/vectors/ethlib/xmss/` | EthLib's `verify` and `signature_index` cases | `./sync-vectors.sh <ethlib-commit>` |
| `contracts/test/vectors/leanxmss_pop.json` | Proofs of possession, for the tests here and for the tests of the registration contracts in sys-asm | `cargo run --release` |
| `contracts/test/vectors/leaf0/verify/` | `verify` cases at leaf 0, in EthLib's format, for the tests of the verifier in sys-asm | A test in `contracts/` |

```sh
./sync-vectors.sh <ethlib-commit>   # copies EthLib's cases at that commit and records it
./sync-vectors.sh --check           # checks the copy against the commit recorded (CI runs it)
cargo run --release                 # ~30 s on 16 cores
```

The cases at leaf 0 are built in Solidity, without a secret key, and
[`contracts/README.md`](../contracts/README.md) says how to write them again. Their outputs are
what the Solidity verifiers answer, and the generator checks them against leanVM's `verify`. Run
this after writing them:

```sh
cargo run --release -- --check ../contracts/test/vectors/leaf0/verify
```

The generator (`src/main.rs`) signs with leanVM's Rust implementation of leanXMSS, at the commit
pinned in [`Cargo.toml`](Cargo.toml). leanVM tests it on the same EthLib cases. The outputs are
committed; CI does not regenerate them.

A proof signs the chain ID, so tests that run on another chain need vectors of their own:

```sh
cargo run --release -- --chain-id 1 --proofs 17 --out <path>
```

`--proofs` sets the number of valid proofs, up to 25. Leaf 0 of a key signs for one chain only, so
the keys of any chain but 31337 have the chain ID in their seed.

To follow a newer spec:

1. Run `./sync-vectors.sh` with the new EthLib commit.
2. Fix the Solidity verifiers until they pass EthLib's cases: first
   `contracts/test/helpers/LeanXmssReference.sol`, which is written with loops, and then the
   template and the script that generate `contracts/src/LeanXmss.sol`.
3. If the scheme changed, move the leanVM commit in `Cargo.toml` to one that follows it and run
   the generator again.
4. A change to the hashing changes every digest, so the randomizers of the signatures that the
   tests build are no longer the right ones. `test_PrintCounters`, in
   `contracts/test/LeanXmssReference.t.sol`, finds them again, and its comment has the command.
   Then write the cases at leaf 0 again and check them, as above.
5. Change the verifier that the registration contracts include, which is
   `src/common/leanxmss.eas` in sys-asm. sys-asm copies the vectors from here again with its
   `scripts/pq_vectors.sh`. Then copy its test wrapper here and run the long profile on it, as
   [`contracts/README.md`](../contracts/README.md) says.
