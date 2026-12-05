# Contracts

Foundry project for the Solidity leanXMSS verifier and for the tests of the verifier of sys-asm.
Run all commands from this directory.

`src/` has one file, `LeanXmss.sol`. It is the leanXMSS verifier, a library with internal
functions only, so a contract that uses it inlines it. It is [generated](#the-verifier).

[EIP-8483](https://github.com/ethereum/EIPs/pull/12609)'s two request contracts are in
[ethereum/sys-asm](https://github.com/ethereum/sys-asm), written in geas:
`src/pq_validator_registrations` for validators and `src/pq_builder_registrations` for builders.
A request carries a leanXMSS proof of possession of the XMSS key it registers, so an invalid one
reverts and never reaches the consensus layer. The contracts check the proof themselves: both
include `src/common/leanxmss.eas`, a verifier written in geas. A proof has to be at leaf 0, and
each contract checks that itself, before it runs the verifier, which takes any leaf.

sys-asm tests that verifier and its contracts with the vectors of [`vectors/`](../vectors/),
which it copies. In the other direction, `scripts/copy-wrapper.sh` copies the bytecode of that
verifier here, behind a test wrapper, and `test/SysAsmWrapper.t.sol` runs it on the tests that
the two verifiers in Solidity pass. [The tests](#the-tests) has more on them.

## The proof of possession

The proof is a signature at leaf 0 of
`M = keccak256(DOMAIN ‖ chain_id ‖ bls_pubkey ‖ xmss_pubkey)`, which binds the XMSS key to one
BLS key on one chain. Leaf 0 is the one EIP-8450 reserves for proofs of possession, and a leaf
must not sign two different messages (issue #2), so a key goes with one BLS key on one chain.
leanXMSS is specified in leanVM, in the note of
[`doc/lean_xmss`](https://github.com/leanEthereum/leanVM/tree/main/doc/lean_xmss) and its statement
[`formal/Statement/LeanXmss.lean`](https://github.com/leanEthereum/leanVM/blob/main/formal/Statement/LeanXmss.lean);
[`xmss/`](../xmss/) has the release this repository follows and the proof-of-possession format.

A builder request is `bls_pubkey (48) ‖ xmss_pubkey (32) ‖ signature (1556)`, which is 1636
bytes. A validator request has 32 more bytes of `pq_data` before the signature, which the proof
doesn't sign.

[`vectors/leanxmss_pop.json`](../vectors/leanxmss_pop.json) has 62 requests: proofs that a
contract has to accept, and requests that it has to reject, each one for a mistake that a
contract can make. `test/ProofOfPossession.t.sol` checks that they are what the file says, on
both Solidity verifiers. Whether a signature verifies doesn't say that an entry is the request
that its field names, since junk doesn't verify either, so the test computes each entry again
from its bytes:

- `proofs` and `zeroLastSibling` sign `M` at leaf 0.
- `leafPowersOfTwo` and `leafSeveralBits` verify at their leaf for the `M` of their own keys, so
  only a contract's check of the leaf rejects them. The first has a request for each bit of the
  index.
- Each entry of `wrongMessage` signs what a wrong computation of `M` gives, such as `M` without
  the domain, which the test computes again.
- `notCodeword` fails the codeword check and reaches the root of its key, and `wrongRoot` has a
  codeword and misses the root.
- `twoLayer` is a proof of the two-layer scheme, of 2404 bytes, and each entry of `otherChain`
  is a proof for the chain that it names.

The [README of the vectors](../vectors/README.md#proofs-of-possession) has every field. sys-asm
tests its registration contracts with the same requests.

## The verifier

`src/LeanXmss.sol` is generated. `scripts/generate-verifier.py` writes it from
`scripts/LeanXmss.sol.template`, and CI fails if the file isn't what the script writes.

```sh
python3 scripts/generate-verifier.py
```

A verification runs 93 Keccak calls: one for the digest, 59 chain steps, one for the leaf and
32 nodes of the path. They cost 4.1k gas, and the generated verifier spends 7.3k more at leaf 0:

- The chains and the levels of the path are unrolled, one block each, so every offset and mask
  is a constant.
- It works at fixed memory addresses, and copies the signature to one of them, once. If the
  caller has allocated memory there, it saves it and puts it back.
- A path at index zero, which the one of a proof of possession is, has its own code: every node
  is a left child, and only the level changes in its address.

`test/helpers/LeanXmssReference.sol` is the verifier with loops. It is written to be read next
to leanVM's note: plain Solidity with no assembly, with the names and the order of the note,
and the formula of each hash above it. It takes about 740k gas for a signature. Besides `verify`
it has `root`, which gives the root that a signature reaches and whether its digest is a
codeword, each whatever the other is, so a test can tell which check rejects a signature.

## The tests

`test/VerifierConformance.sol` has what every verifier of leanXMSS has to pass, with the
verifier under test behind one function. A contract for each verifier runs it:

| Contract | Verifier |
| --- | --- |
| `VerifierWithLoopsTest` | `test/helpers/LeanXmssReference.sol` |
| `UnrolledVerifierTest` | `src/LeanXmss.sol` |
| `SysAsmWrapperTest` | The bytecode of the verifier of sys-asm, behind its test wrapper |

The three run the same tests:

- The 754 cases of [`vectors/`](../vectors/), one test per suite. A verifier has to give the
  output of each one.
- The cases that verify take each of the 64 chains at each of its four digits, over the cases
  at leaf 0 and again over the ones at the other leaves. So every branch of an unrolled
  verifier runs on a signature that it accepts.
- A signature of any size from 0 to 1700 bytes but 1556 is rejected, and so is one with 256
  bytes more and with 65,536 more, which a comparison of the low bytes of the size takes for
  the right one.
- A case that verifies is rejected with any one of its 12,960 bits changed, and with any two of
  the 97 parts of 16 bytes of its signature swapped, unless the two are equal.
- Fuzz tests on signatures that the tests build without a secret key, with
  `test/helpers/LeanXmssBuilder.sol`. Verifying only computes a root again, so the chain values
  and the siblings can be any bytes, and the key gets the root that they reach. A run gives a
  committed case new chain values and siblings, or it searches for the randomizer of a
  signature at a random leaf, whose digest is a codeword or has digits that sum to 132 or to
  134. Another test gives the verifier random bytes, which it has to reject.

A built signature has the root that the verifier with loops gives, so for that verifier the
fuzz tests only say something about what it rejects.

Some tests are for one verifier:

- The verifier with loops fails each case for the checks that `cases.json` says, the codeword
  or the root, and for no other. It also computes the values of each trace of `vectors/trace`,
  which the generator writes from leanVM's functions.
- The unrolled verifier leaves the memory of its caller as it was, gives the same answer over
  memory full of `0xff`, and never takes more gas than [its bound](#gas-of-a-verification).
- The wrapper rejects calldata of every other size. A rejection is a revert with no data and
  with gas left, since a halt on a bad jump would read as a rejection too. Its code has no
  opcode that reads or writes state.

The other test files:

| File | What it tests |
| --- | --- |
| `test/Vectors.t.sol` | `test/helpers/LeanXmssSuites.sol` names every case, by suite and family, with its leaf and the checks that it fails. The list, `cases.json` and the directories have to be the same cases, so a test can't pass on a list that the generator cut short |
| `test/LeanXmssParts.t.sol` | The codeword check and the address of a node of the path, on any input. Neither has a hash in it, and signatures only reach a few of the digests that the check takes. The script that writes the verifier writes the two alone too, in `test/helpers/LeanXmssParts.sol`, from the same text |
| `test/LeanXmss.t.sol` | `signatureIndex`, which reads the leaf index of a signature without verifying it |
| `test/ProofOfPossession.t.sol` | [The requests](#the-proof-of-possession) of `leanxmss_pop.json` |
| `test/VerifyGas.t.sol` | The [gas snapshot](#gas-of-a-verification) |

### The long run

`forge test` takes seconds. On the unrolled verifier it changes every bit and swaps every two
parts of three cases: at leaf 0, at the last leaf and at a leaf with mixed bits. The verifier
with loops takes 10G gas for every changed bit of one case, so by default it changes two bits
of each part and swaps the parts that are next to each other. The `deep` profile is the long
run:

```sh
FOUNDRY_PROFILE=deep forge test --fuzz-seed <seed>
```

On the unrolled verifier it changes every bit and swaps every two parts of each of the 232
cases that verify. On the one with loops it does that for those three cases, and the shorter
test for the 232. The fuzz tests run up to 10,000 times, where they run up to 256. It takes
about 4 minutes on 16 threads. The workflow `nightly` runs it each night with a new seed, which
it prints. A night that fails opens an issue with the seed, and
`gh workflow run nightly.yml -f seed=<seed>` runs it again.

### The mutants

The cases have to be enough, so that a verifier with a mistake fails one of them.
`test/helpers/LeanXmssReference.mutants.toml` is a table of 228 mutants of the verifier with
loops, which are the verifier with one mistake each, like `>=` in the codeword check or a path
of 31 levels. Each row names the cases that have to show its mistake.

```sh
python3 scripts/mutants.py                  # each mutant on the cases that its row names
python3 scripts/mutants.py --every-case     # each mutant on every case
python3 scripts/mutants.py --only <regex>   # the mutants whose name matches
```

The script writes the mutants to `mutants/`, which git ignores, and replays the cases on each.
It fails on a mutant that its cases don't catch, and then a case is missing. A mutant that
accepts more than the verifier has to accept a rejected case that its row names. That it also
rejects a case that verifies doesn't count. No case catches five of the mutants, and their rows
say why: four ignore one of the high bits of the digit sum, and one compares the size on its
two low bytes. `test/LeanXmssParts.t.sol` has the digests that show the first four in a
codeword check, and the test of every size has the signature that shows the last one.

CI runs the first command, which takes half a minute on 16 cores. The workflow `nightly` runs
the second one, which takes 15 minutes of CPU time and prints every case that catches each
mutant.

### A window of consecutive leaves

`test_Sweep` runs a verifier on a signature at each leaf of a window of consecutive leaves,
which leanVM signs under one key. The signatures aren't committed, so the test only runs when
it is asked to. `scripts/sweep.sh` signs a window with the generator in [`xmss/`](../xmss/),
and runs the test on the two verifiers in Solidity:

```sh
./scripts/sweep.sh                                     # the first 2^15 leaves
./scripts/sweep.sh --from 0xfffff000 --count 0x1000    # another window, here the last leaves
./scripts/sweep.sh --key <name>                        # another key
./scripts/sweep.sh --part 3/8                          # the third of 8 parts of the window
```

The default window takes 53 MB and about 45 minutes of CPU time to sign, 3 and a half on 16
cores, and the test a minute and a half more. The workflow `every reserved leaf` runs it, in
one job. Its name and its window are from the two-layer verifier of sys-asm, which only
accepted those leaves. On a pull request it does nothing while `test/sys-asm/PENDING` exists,
and a run that someone starts always runs: `gh workflow run every-reserved-leaf.yml`.

### The verifier of sys-asm

`test/SysAsmWrapper.t.sol` runs the tests above on the verifier of sys-asm. sys-asm replays the
committed cases on it and has no other verifier to compare it with, so this is where its
bytecode runs on signatures that a test builds, on every changed bit of a case and on calldata
of every size.

The bytecode is the test wrapper that sys-asm assembles around the verifier, in
`test/sys-asm/leanxmss_test/main.hex`, and `test/sys-asm/COMMIT` has the commit it was copied
from. The tests say nothing about a later commit. The wrapper takes
`key (32) ‖ message (32) ‖ signature (1556)`, and returns the word 1 or reverts with no data.

The committed wrapper is still the one of the two-layer scheme, which rejects every signature
of 1556 bytes, and so is `scripts/copy-wrapper.sh`, which copied it. So these tests are skipped
while `test/sys-asm/PENDING` exists, and CI prints a warning for it. They come back when
sys-asm has the verifier for one tree.

## Gas of a verification

`test/VerifyGas.t.sol` snapshots `verify` in `snapshots/verify.json`, for three signatures:
at leaf 0, at the last leaf and leanVM's test signature. CI runs the tests with
`--gas-snapshot-check true`, so a number that changes fails there. Without the flag,
`forge test` writes the file again.

| | Two layers | One tree |
| --- | --- | --- |
| Signature | 2404 bytes | 1556 bytes |
| Keccak calls | 172, for 7.6k gas | 93, for 4.1k gas |
| `verify` at leaf 0 | 20,447 gas | 11,350 gas |
| `verify` at the other leaves of the snapshot | 22,682 to 22,865 gas | 13,592 and 13,696 gas |

The gas of a signature that verifies depends on its leaf and on the digits of its digest, and
on nothing else. `test/UnrolledVerifier.t.sol` has a model of it, and a test that the model
gives the gas of each of the 232 cases that verify, to the unit:

- 11,419 gas at leaf 0, where a proof of possession is, and 13,534 at another leaf, whose path
  takes the code for any index.
- 10 more for each node of the path that is a right child, which is a bit of the leaf index.
- The digits of a codeword sum to 133, so every signature that verifies has the same 59 chain
  steps. What differs is the tests that a chain makes to find its digit. Counted against a
  chain at digit 2 or 3, a chain at digit 0 takes 21 gas less and one at digit 1 takes 1 more.
  The first chain has numbers of its own, since the compiler lays it out in another way.

So a proof of possession verifies in 11,020 to 11,454 gas, and a signature at another leaf in
up to 13,889. That is the bound that every verification of the tests is checked against, and a
signature that doesn't verify costs no more. `scripts/gas-model.py` finds the numbers of the
model again after a change of the verifier.

Those numbers are for a call in new memory. When its caller has allocated memory, `verify`
copies what it writes over and puts it back, which adds up to 559 gas for 4 kB.

A registration also pays the calldata of the signature. Its 1556 bytes cost up to 24,896 gas,
at 16 gas per nonzero byte and 4 per zero byte, and 99,584 at the calldata floor of 64 gas per
byte.

## Development

Tests run on Amsterdam as Foundry 1.9.0 implements it (`hardfork` in `foundry.toml`). The
contracts are compiled for Osaka, since solc 0.8.38 targets Amsterdam only in experimental mode.

```sh
python3 scripts/generate-verifier.py   # after a change to the verifier's template or script
python3 scripts/gas-model.py           # the numbers of the gas model, after a change of the verifier
forge build
forge test
python3 scripts/mutants.py
forge fmt
```
