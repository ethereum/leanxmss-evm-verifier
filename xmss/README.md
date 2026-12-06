# leanXMSS

Registration proofs of possession are leanXMSS signatures. The spec is in leanVM: the note
"leanXMSS for Ethereum PQ-Consensus" in
[`doc/lean_xmss`](https://github.com/leanEthereum/leanVM/tree/main/doc/lean_xmss), and its
statement in Lean,
[`formal/Statement/LeanXmss.lean`](https://github.com/leanEthereum/leanVM/blob/main/formal/Statement/LeanXmss.lean),
which leanVM's security proof is about.

This repository follows leanVM at the release in
[`vectors/leanvm/RELEASE`](../vectors/leanvm/RELEASE), and
[`vectors/leanvm/COMMIT`](../vectors/leanvm/COMMIT) has the commit of its tag. The cases, the
statement and the Rust implementation that signs the vectors are the ones of that commit. The
Solidity verifier (`contracts/src/LeanXmss.sol`) must match the spec at that commit byte for byte.

| | |
| --- | --- |
| Tree | One XMSS tree of height 32 |
| Leaf indices | 2³², each a one-time key |
| Public key | 32 bytes: root (16) ‖ public parameter (16) |
| Signature | 1,556 bytes: leaf index (u32 little-endian) ‖ randomizer (16) ‖ 64 chain values (1,024) ‖ 32 siblings (512) |
| Codeword | A digest whose 64 digits of two bits sum to 133 |
| Verification | 93 Keccak-256 calls: the digest, 59 chain steps, the leaf and the 32 nodes of the path |

## Registration proof of possession

leanVM doesn't define this part, so it is specified here.

A proof of possession is a signature at leaf index 0 of

```
M = K(DOMAIN ‖ chain_id (32) ‖ bls_pubkey (48) ‖ xmss_pubkey (32))
```

with `K` Keccak-256, `DOMAIN = K("leanXMSS registration proof of possession v1")` and the chain
ID a big-endian word. A leanXMSS signature carries its leaf index, and the registration contracts
reject a proof at any other leaf than 0. They check the leaf themselves, since the verifier that
they include takes a signature at any leaf.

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

## The generator

`src/` is the generator of [`vectors/`](../vectors/). It signs with leanVM's Rust implementation
of leanXMSS, at the release that [`Cargo.toml`](Cargo.toml) names, and it has no other
dependency. It builds with the Rust that [`rust-toolchain.toml`](rust-toolchain.toml) names,
which rustup installs on the first run.

```sh
cargo run --release -- vectors            # writes the vectors, in ~3 s on 16 cores
cargo run --release -- vectors --check    # fails unless the committed vectors are the ones it would write (CI runs it)
cargo run --release -- check ../vectors/cases.json ../vectors/leanxmss_pop.json   # leanVM's Rust verify on every case and proof (CI runs it)
cargo test --release                      # the tests of the generator, ~10 s
```

`vectors` writes every file of `vectors/` but leanVM's own and the sums: the cases of each
suite with its `format.md`, the traces, `leanxmss_pop.json` and `cases.json`. CI runs
`vectors --check`, so nobody edits a vector by hand. The
[README of the vectors](../vectors/README.md) says what each file is.

The key that the spec gives for a seed is over the 2³² leaves, and building it takes hours. So
most cases are under a key that leanVM builds over one leaf, or over a short range of them.
Others have no secret key behind them. Verifying only computes a root again, so the generator
draws the chain values and the siblings, and gives the key the root that they reach. Then it
searches for the randomizer whose digest is the one that the case asks for. The search runs on
every core and returns the first counter that fits, so the bytes don't depend on the number of
cores.

A one-time key that signs two digests is broken. The generator fails if a key is opened at one
leaf for two of them, over everything that a run writes, and `vectors --check` looks at the
committed files too.

| Module | Contents |
| --- | --- |
| `leanvm` | The only module that calls leanVM's API, with the sizes of the scheme |
| `suites/` | One file per suite, with the text of its `format.md`, and the tests over all of them |
| `build` | Signatures without a secret key, and the search for a digest |
| `explain` | Verification step by step, which finds the checks that a case fails. `cases.json` has what it finds |
| `pop` | The proofs of possession |
| `trace` | The traces |
| `sweep` | Signatures at consecutive leaves of one key, which aren't committed |
| `check` | leanVM's `verify` on committed files |
| `case`, `fixtures` | The files of a case and `cases.json`, and what the generator can't sign, from `fixtures/` |
| `cli`, `json`, `bytes`, `threads` | The arguments, JSON with no dependency, hex and seeds, and work on every core |

The rest is three scripts:

```sh
./sync-vectors.sh <leanvm-tag>   # copies leanVM's two test files at that release, writes their 12 cases and records the tag and its commit
./sync-vectors.sh --check        # checks the copy, and that Cargo.toml and Cargo.lock are at that release (CI runs it)
./sums.sh                        # writes ../vectors/SHA256SUMS
./sums.sh --check                # checks the sums (CI runs it)
./leanvm-verify.sh               # runs the verify of leanVM's statement on every case and on leanxmss_pop.json (CI runs it)
```

`./leanvm-verify.sh` builds leanVM's statement of the scheme at the commit in `COMMIT`, with the
Lean toolchain and the packages that leanVM names there. It fails unless the `verifyWithKeccak`
of the statement gives the output of every case of `cases.json`, and the answer that each
signature of `leanxmss_pop.json` says. It prints the commit that it ran. The statement is
another implementation than the Rust one that signs.

It needs `lake`, which [elan](https://lean-lang.org/install) installs. The statement imports
Mathlib and VCVio, so the first run takes about 3 minutes on 16 cores and 8 GB in
`leanvm-verify/build`, most of them Mathlib's build, which is downloaded. The next runs take
about a minute.

### Other chains and other leaves

A proof signs the chain ID, so tests that run on another chain need a file of their own:

```sh
cargo run --release -- pop --chain-id 1 --proofs 17 --out <file>
```

`--chain-id` takes a number in decimal or in hex, of up to 32 bytes, and `--proofs` sets the
number of proofs that register. Leaf 0 of a key signs for one chain only, so the keys of a file
have the chain ID in their seed.

`sweep` signs at each leaf of a window of consecutive leaves, under one key:

```sh
cargo run --release -- sweep --from 0 --count 4096 [--key <name>] --out <directory>
```

`contracts/scripts/sweep.sh` runs it on 23 windows over the whole tree and then the test that
reads the signatures, and
[`contracts/README.md`](../contracts/README.md#windows-of-consecutive-leaves) has more on it.

## To follow a newer spec

A change of the scheme breaks every signature, so the tests of `contracts/` fail from the first
step to the sixth. The move to one tree took these steps, in this order:

1. Run `./sync-vectors.sh` with the tag of the new release, set the `tag` of both crates in
   `Cargo.toml` to it, and build, so that `Cargo.lock` has its commit. One commit of leanVM
   moves the cases, the statement and the signer, and `./sync-vectors.sh --check` fails while
   they differ. The script stops if leanVM's test files aren't the ones that it knows how to
   convert, and then the script is the first thing to change.
2. Run `./leanvm-verify.sh`, which says which of the committed cases the new spec gives another
   output for. `leanvm-verify/VerifyCases.lean` reads a signature into the types of the
   statement, so a change of the sizes is a change there.
3. Fix the verifier with loops, `contracts/test/helpers/LeanXmssReference.sol`, until it gives
   the output of leanVM's cases. Read it against the note and the statement line by line. Its
   header names the release that it was read against.
4. Fix the generator. `src/leanvm.rs` has what it takes from leanVM. If the scheme changed, run
   `cargo run --release -- vectors` and `./sums.sh`, since every signature was for the old one.
   The generator searches for its digests on every run, so no table of randomizers has to be
   found again. `cargo test --release` says whether each family still has the cases that its
   name says, and the `check` and `./leanvm-verify.sh` whether leanVM gives their outputs.
5. Fix the script and the template that write `contracts/src/LeanXmss.sol`. Then
   `contracts/scripts/gas-model.py` gives the new numbers of the gas model, and `forge test`
   writes the gas snapshot again.
6. Name the new cases in `contracts/test/helpers/LeanXmssSuites.sol`, and run the tests of
   `contracts/`, with the `deep` profile too.
7. Run `contracts/scripts/mutants.py`. It stops on a row whose text the verifier with loops no
   longer has, and on a mutant that the new cases don't catch.
8. Change what is downstream. The verifier that the registration contracts include is
   `src/common/leanxmss.eas` in sys-asm, which copies the vectors from here again. The
   bytecode of its test wrappers and of the two contracts is then copied here, with
   `contracts/scripts/copy-wrapper.sh`. `contracts/scripts/gas-model.py` gives the gas of each
   wrapper, and `contracts/scripts/bytecode-mutants.py --update` the mutants of the new
   bytecode that no case catches. Each one needs a reason, or a new case. The genesis
   generator of the devnets gets the new contracts after that, and `devnet/registrations.sh`
   names the commit or the image of it that has them.

sys-asm and the genesis generator follow later than this repository. In between, the tests of
`contracts/test/SysAsmWrapper.t.sol` fail on the old bytecode, so the move to one tree parked
them behind a file until sys-asm had the new verifier. The registrations on a devnet waited
behind another one, until a commit of the genesis generator had the new contracts.

One case is signed under leanVM's test key, with the one-time key that the generator computes
from the public seed of that key. The generator has two functions of leanVM that aren't public
for that, and it stops unless they give leanVM's own test signature again, so a change of
leanVM there shows at once. `fixtures/two_layer.json` is a proof of the two-layer scheme, which
leanVM can no longer sign. It gives the requests of the old size that a contract has to reject.
