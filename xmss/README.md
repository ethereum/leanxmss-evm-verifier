# leanXMSS

Registration proofs of possession are leanXMSS signatures. The spec is in leanVM: the note
"leanXMSS for Ethereum PQ-Consensus" in
[`doc/lean_xmss`](https://github.com/leanEthereum/leanVM/tree/main/doc/lean_xmss), and its
statement in Lean,
[`formal/Statement/LeanXmss.lean`](https://github.com/leanEthereum/leanVM/blob/main/formal/Statement/LeanXmss.lean),
which leanVM's security proof is about.

This repository follows leanVM at the commit in
[`contracts/test/vectors/leanvm/COMMIT`](../contracts/test/vectors/leanvm/COMMIT). The cases, the
statement and the Rust implementation that signs the vectors are the ones of that commit. The
Solidity verifier (`contracts/src/LeanXmss.sol`) must match the spec at that commit byte for byte.

| | |
| --- | --- |
| Public key | 32 bytes: root (16) ‖ public parameter (16) |
| Signature | 2,404 bytes: leaf index (u32 little-endian) ‖ bottom layer (1,200) ‖ top layer (1,200) |
| Leaf indices | 2³², each a one-time key |
| Verification | 172 Keccak-256 calls |

## Registration proof of possession

leanVM doesn't define this part, so it is specified here.

A proof of possession is a signature at leaf index 0 of

```
M = K(DOMAIN ‖ chain_id (32) ‖ bls_pubkey (48) ‖ xmss_pubkey (32))
```

with `K` Keccak-256, `DOMAIN = K("leanXMSS registration proof of possession v1")` and the chain
ID a big-endian word. A leanXMSS signature carries its leaf index, and the registration contracts
reject a proof at any other leaf than 0. They check the leaf themselves, since the verifier that
they include accepts a signature at any reserved leaf. The reserved leaves of a key are its
first ones, as many as `XMSS_RESERVED_LEAVES` in the consensus specs.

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
| `contracts/test/vectors/leanvm/xmss/` | leanVM's `verify` and `signature_index` cases | `./sync-vectors.sh <leanvm-commit>` |
| `contracts/test/vectors/leanxmss_pop.json` | Proofs of possession, for the tests here and for the tests of the registration contracts in sys-asm, and the number of reserved leaves | `cargo run --release` |
| `contracts/test/vectors/reserved/verify/` | `verify` cases at the reserved leaves and past them, in leanVM's format, signed under eight keys | `cargo run --release -- --reserved <directory>` |
| `contracts/test/vectors/leaf0/verify/`, `leaf_last/verify/` and `leaf_mixed/verify/` | The same 66 `verify` cases at three reserved leaves, in leanVM's format, for the tests of the verifier in sys-asm | A test in `contracts/` |
| `contracts/test/vectors/index_check/verify/` | `verify` cases that the verifier in sys-asm only rejects at its check of the leaf index | A test in `contracts/` |

```sh
./sync-vectors.sh <leanvm-commit>   # copies leanVM's cases at that commit and records it
./sync-vectors.sh --check           # checks the copy and the commit of Cargo.toml against the commit recorded (CI runs it)
./leanvm-verify.sh                  # runs the verify of leanVM's statement on the cases and on leanxmss_pop.json (CI runs it)
cargo run --release                 # ~5 s on 16 cores
cargo run --release -- --reserved ../contracts/test/vectors/reserved/verify   # ~10 s
```

The fixed cases and the ones of the index check are built in Solidity, without a secret key, and
[`contracts/README.md`](../contracts/README.md) says how to write them again. Their outputs are
what the Solidity verifiers answer, and the generator checks them against leanVM's Rust
`verify`, with the signatures of `leanxmss_pop.json`. CI runs this, and so should you after
writing any directory of cases:

```sh
cargo run --release -- --check $(find ../contracts/test/vectors -type d -name verify) \
  ../contracts/test/vectors/leanxmss_pop.json
```

The cases that aren't leanVM's are checked against the spec too. `./leanvm-verify.sh` builds
leanVM's statement of the scheme at the commit in `COMMIT`, with the Lean toolchain and the
packages that leanVM names there. It fails unless the `verifyWithKeccak` of the statement gives
the output of every case, in every directory named `verify`, and accepts every signature of
`leanxmss_pop.json`. It says which commit it ran. The statement is another implementation than
the Rust one that signs.

It needs `lake`, which [elan](https://lean-lang.org/install) installs. The statement imports
Mathlib and VCVio, so the first run takes about 3 minutes on 16 cores and 8 GB in
`leanvm-verify/build`, most of them Mathlib's build, which is downloaded. The next runs take
half a minute.

The generator (`src/main.rs`) signs with leanVM's Rust implementation of leanXMSS, at the commit
pinned in [`Cargo.toml`](Cargo.toml), which is the one in `COMMIT`. leanVM tests it on the same
cases that `sync-vectors.sh` copies. It builds with the Rust that
[`rust-toolchain.toml`](rust-toolchain.toml) names, which rustup installs on the first run. The
outputs are committed; CI does not regenerate them.

It also signs at every reserved leaf of one key, for a test of `contracts/` that runs the
verifier of sys-asm on all of them. That takes 12 minutes on 16 cores and 80 MB, which aren't
committed. `--key <name>` signs under another key, and `--part <i>/<n>` signs only one of `n`
parts of the leaves. `contracts/scripts/every-reserved-leaf.sh` signs and runs the test, and
[`contracts/README.md`](../contracts/README.md) has more on it.

### The number of reserved leaves

The consensus specs haven't settled `XMSS_RESERVED_LEAVES`. Here the number is `RESERVED_LEAVES`
in `src/main.rs`, and nowhere else: the generator writes it in `leanxmss_pop.json`, as
`reservedLeaves`, and the tests of `contracts/` read it there. To change it, change that
constant and write the vectors that depend on it again:

```sh
cargo run --release
cargo run --release -- --reserved ../contracts/test/vectors/reserved/verify
(cd ../contracts && LEANXMSS_WRITE_VECTORS=true FOUNDRY_GAS_LIMIT=200000000000 \
  forge test --match-test CasesAreCommitted)
```

Then check the cases with `--check`, as above, and run the tests of `contracts/`. The wrapper of
sys-asm in `contracts/test/vectors/sys-asm` has to be one that verifies at that many leaves.

A proof signs the chain ID, so tests that run on another chain need vectors of their own:

```sh
cargo run --release -- --chain-id 1 --proofs 17 --out <path>
```

`--proofs` sets the number of valid proofs, up to 25. Leaf 0 of a key signs for one chain only, so
the keys of any chain but 31337 have the chain ID in their seed.

To follow a newer spec:

1. Run `./sync-vectors.sh` with the new leanVM commit, and set the `rev` of both crates in
   `Cargo.toml` to it. One commit moves the cases, the statement and the signer, and
   `./sync-vectors.sh --check` fails while they differ. `./leanvm-verify.sh` then says which of
   the other cases the new spec gives another output for.
2. Fix the Solidity verifiers until they pass leanVM's cases: first
   `contracts/test/helpers/LeanXmssReference.sol`, which is written with loops, and then the
   template and the script that generate `contracts/src/LeanXmss.sol`.
3. If the scheme changed, run the generator again, since it signed the vectors with the old
   one. `src/main.rs` may need changes for leanVM's new API.
4. A change to the hashing changes every digest, so the randomizers of the signatures that the
   tests build are no longer the right ones. `test_PrintCounters`, in
   `contracts/test/LeanXmssReference.t.sol`, finds them again, and its comment has the command.
   Then write the fixed cases and the ones of the index check again and check them, as above.
5. Change the verifier that the registration contracts include, which is
   `src/common/leanxmss.eas` in sys-asm. sys-asm copies the vectors from here again with its
   `scripts/pq_vectors.sh`. Then copy its test wrapper here and run the long profile on it, as
   [`contracts/README.md`](../contracts/README.md) says.
