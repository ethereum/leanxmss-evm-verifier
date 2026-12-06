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
verifier here, behind its test wrappers, and `test/SysAsmWrapper.t.sol` runs it on the tests
that the two verifiers in Solidity pass. [The tests](#the-tests) has more on them.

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
| `SysAsmWrapperTest`, `SysAsmBuilderOffsetsTest`, `SysAsmValidatorOffsetsTest` | The bytecode of the verifier of sys-asm, behind each of the three builds of its test wrapper |

The five run the same tests:

- The 755 cases of [`vectors/`](../vectors/), one test per suite, as
  [`cases.json`](../vectors/README.md#casesjson) lists them. A verifier has to give the output
  of each one. The tests of the generator say which cases the list has to have.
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
- A build of the wrapper rejects calldata of every other size. A rejection is a revert with no
  data and with gas left, since a halt on a bad jump would read as a rejection too. No call
  takes more gas than [the bound of the build](#gas-of-a-verification), and with less gas than
  a verification takes a build never returns 1. Its code has the opcodes of a list and no
  other, and none of them reads or writes state.

The other test files:

| File | What it tests |
| --- | --- |
| `test/Vectors.t.sol` | `cases.json`, the list that the tests of the verifiers take the cases from, has the number of cases of each suite, and the directories of `vectors/` are those cases and no other. So no test passes on a list that was cut short. The outputs of the list follow from the checks that it says a case fails. And the cases that verify take each of the 64 chains at each of its four digits, over the cases at leaf 0 and again over the ones at the other leaves, so every branch of an unrolled verifier runs on a signature that it accepts |
| `test/LeanXmssParts.t.sol` | The codeword check and the address of a node of the path, on any input. Neither has a hash in it, and signatures only reach a few of the digests that the check takes. The script that writes the verifier writes the two alone too, in `test/helpers/LeanXmssParts.sol`, from the same text. `SysAsmCodewordCheckTest`, in `test/SysAsmWrapper.t.sol`, runs the tests of the codeword check on the one of sys-asm, which sys-asm assembles alone behind a wrapper |
| `test/SignatureIndex.t.sol` | `signatureIndex`, which reads the leaf index of a signature without verifying it |
| `test/ProofOfPossession.t.sol` | [The requests](#the-proof-of-possession) of `leanxmss_pop.json` |

### The long run

`forge test` takes seconds. On the unrolled verifier and on each build of the wrapper of
sys-asm it changes every bit and swaps every two parts of three cases: at leaf 0, at the last
leaf and at a leaf with mixed bits. The verifier with loops takes 10G gas for every changed bit
of one case, so by default it changes two bits of each part and swaps the parts that are next
to each other. The `deep` profile is the long run:

```sh
FOUNDRY_PROFILE=deep forge test --fuzz-seed <seed>
```

On the unrolled verifier and on each build it changes every bit and swaps every two parts of
each of the 233 cases that verify. On the one with loops it does that for those three cases,
and the shorter test for the 233. The fuzz tests run up to 10,000 times, where they run up to
256. It takes about 8 minutes on 16 threads. The workflow `nightly` runs it each
night with a new seed, which it prints, in a job for the verifiers in Solidity and one for each
build of the wrapper. A night that fails opens an issue with the seed, and
`gh workflow run nightly.yml -f seed=<seed>` runs it again.

### The mutants

The cases have to be enough, so that a verifier with a mistake fails one of them.
`test/helpers/LeanXmssReference.mutants.toml` is a table of 228 mutants of the verifier with
loops, which are the verifier with one mistake each, like `>=` in the codeword check or a path
of 31 levels. Each row names the cases that have to show its mistake.

```sh
python3 scripts/reference-mutants.py                 # each mutant on the cases of its row
python3 scripts/reference-mutants.py --every-case    # each mutant on every case
python3 scripts/reference-mutants.py --only <regex>  # the mutants whose name matches
```

The script writes the mutants to `mutants/`, which git ignores, and replays the cases on each.
It fails on a mutant that its cases don't catch, and then a case is missing. A mutant that
accepts more than the verifier has to accept a rejected case that its row names. That it also
rejects a case that verifies doesn't count. No case catches five of the mutants, and their rows
say why: four ignore one of the high bits of the digit sum, and one compares the size on its
two low bytes. `test/LeanXmssParts.t.sol` has the digests that show the first four in a
codeword check, and the test of every size has the signature that shows the last one.

CI runs the first command, which takes half a minute on 16 cores. The second one takes 15
minutes of CPU time and prints every case that catches each mutant. It fails for nothing that
the first one passes, so no workflow runs it: it is for writing a row, to see which cases
catch its mutant.

### The mutants of the bytecode

sys-asm has no second verifier to put mistakes in, so the mutants of its verifier are made on
the bytes. `scripts/bytecode-mutants.py` takes each build of the wrapper and changes one thing:

- a bit of the constant of a push, for every bit of every push but the targets of jumps,
- an opcode, for another one that takes and leaves as many words, like `AND` for `OR`, `SHL`
  for `SHR` or `DUP2` for `DUP3`,
- a `JUMPI`, which never jumps or always does.

That is 3,606 mutants of the first build and 3,768 of each of the other two. A mutant runs on
the 755 cases, the ones that verify first, and it is caught when it answers one otherwise than
the build: it returns the word 1 where the build reverts, or the other way, or it takes all
its gas, or reverts with data. The wrapper of the codeword check has 637 more, which run on
digests of every sum.

```sh
python3 scripts/bytecode-mutants.py                  # fails unless the survivors are the listed ones
python3 scripts/bytecode-mutants.py --show <regex>   # also prints what the mutants of that name do
python3 scripts/bytecode-mutants.py --update         # writes the list again, after new bytecode
```

954 of the 11,779 survive. `test/sys-asm/mutants.toml` lists them in 89 entries, each with one
of three ends and the reason for it, and the script checks them:

- `same`: it is the same program. The `OR` of two words with no bit in common is their `ADD`,
  a bit of a mask over a place that is always zero changes nothing, and so on.
- `guard`: it is in the check that a build with offsets makes of its memory after the
  verifier, which passes for every input.
- `offsets`: it makes the loop over the chains run more passes. They change no answer, and
  they write memory past the end that the verifier declares, which the first build can't see.
  The script checks that the two builds with offsets catch the same change.

A survivor with no end is a missing case, and one was. The geas reads the four digits of a
byte of the digest with masks. With `LT` in place of the `AND` that tests the last of them, it
is wrong for a byte of exactly `0x40` and for no other, and no valid case had that byte. The
vectors have it now, in `valid/digest_byte_40`.

The gas of an input doesn't count as a catch. The tests have the gas of each valid case to
the unit, but those numbers are fitted to the code, and a mistake that was there from the start
would have its gas in them. CI runs the script, which takes 11 seconds on 16 cores after the
build.

### The mutants of the two contracts

The contracts are what gets deployed, and the wrappers are other programs around the same
verifier. A contract only gives the verifier leaf 0, so no request can show what its copy of
the verifier does at another leaf. `scripts/contract-mutants.py` finds the verifier in each
contract by matching its instructions with the ones of the build of the wrapper for that
contract. It fails unless they are the whole verifier of the build, the same but for where the
jumps go, and then the mutants of the bytecode are what judges them. Every other instruction
of a contract gets mutants here: the size of a request, the check of the leaf, the message of
a proof, the fee and the queue.

```sh
python3 scripts/contract-mutants.py <path to sys-asm>
```

The judge is the test contract that sys-asm has for each contract, at the commit of
`test/sys-asm/COMMIT`, which takes the runtime under test from an environment variable. The
script runs forge for each of 6,101 mutants: first on a few tests that most mutants fail, and
last on the fuzz tests for 5,000 runs. That takes 21 minutes on 16 cores, so it isn't part of
`ci`. The workflow `contract mutants` runs it when the copied bytecode, the script or the list
of survivors changes, in a job for each contract. `--only validator` or `--only builder` runs
the mutants of one.

103 survive, and `test/sys-asm/contract-mutants.toml` lists them, each with the reason why it
is the same program for every call that a contract can get. A survivor that isn't one is a
test that sys-asm lacks. The first run had 10 of those, for two gaps. The test of the sizes
of a request sent one size and stopped, so a contract that takes a request cut short passed.
And no test sent calldata of another size with no value, which a contract has to reject and a
mutant answered with the fee. sys-asm has both tests now.

### Windows of consecutive leaves

`test_Sweep` runs a verifier on a signature at each leaf of windows of consecutive leaves, which
leanVM signs, each window under a key of its own. The signatures aren't committed, so the test
only runs when it is asked to. `scripts/sweep.sh` signs the windows with the generator in
[`xmss/`](../xmss/), and runs the test on the five verifiers:

```sh
./scripts/sweep.sh                                     # 23 windows over the whole tree
./scripts/sweep.sh --from 0xfffff000 --count 0x1000    # one window, here the last leaves
./scripts/sweep.sh --key <name>                        # other keys
```

The vectors have a case at each leaf that a path can go wrong at alone, each under a key of
one leaf. The sweep is a sample of the leaves around them, under keys whose siblings are real
below the size of a window: the first 2,048 leaves, which go across `2^k` for k up to 10, then
1,024 leaves across `2^k` for each k from 11 to 31, half of them on each side, and the last
1,024, up to `0xffffffff`. That is 24,576 signatures, in 39 MB. They take 25 minutes of CPU
time to sign, 2 on 16 cores, and the test a minute more, most of it on the verifier with
loops. The workflow `nightly` runs the sweep each night under new keys, whose name is the seed
of the night, and `gh workflow run nightly.yml -f key=<name>` runs it under the keys of a name.

### The verifier of sys-asm

`test/SysAsmWrapper.t.sol` runs the tests above on the verifier of sys-asm. sys-asm replays the
committed cases on it and has no other verifier to compare it with, so this is where its
bytecode runs on signatures that a test builds, on every changed bit of a case and on the
sweep.

sys-asm assembles the verifier behind a test wrapper, in three builds, and
`scripts/copy-wrapper.sh` copies their bytecode to `test/sys-asm/`:

| Build | Calldata | How it runs the verifier |
| --- | --- | --- |
| `leanxmss_test` | `key (32) ‖ message (32) ‖ signature (1556)` | In new memory |
| `leanxmss_builder_test` | `message (32) ‖ 16 bytes ‖ key (32) ‖ signature (1556)` | With the offsets that the builder contract gives it, in memory full of `0xff` |
| `leanxmss_validator_test` | `message (32) ‖ 16 bytes ‖ key (32) ‖ 32 bytes ‖ signature (1556)` | The same for the validator contract |

A build returns the word 1 for a signature that verifies, and reverts with no data for anything
else. A contract runs the verifier after other code wrote memory, with the key at offset 48 of
its calldata, and only at leaf 0. The last two builds run it as a contract does, at every
leaf. They don't read the 16 bytes or the 32, and they revert with data if the verifier touches
memory past the end that it declares, which fails every test here.

The script also copies `leanxmss_codeword_test`, which wraps the codeword check alone, and the
runtime of the two contracts, `pq_builder_registrations` and `pq_validator_registrations`,
which the mutants of the contracts and the script of the devnet compare with.

```sh
./scripts/copy-wrapper.sh <path to sys-asm>           # after `make build` there
./scripts/copy-wrapper.sh --check <path to sys-asm>   # writes nothing
```

`test/sys-asm/COMMIT` has the commit that the files are from, and the tests say nothing about
a later one. The script takes the files of the commit that is checked out, after it assembled
the sources of that commit again with its Makefile and its geas. A copy can't say by itself
that it is what the commit gives, so the job `sys-asm` of CI fetches sys-asm at that commit and
runs the script with `--check`.

## Gas of a verification

`test_GasOfTheReadme`, in `test/UnrolledVerifier.t.sol`, has the gas of `verify` for three
signatures: at leaf 0, at the last leaf and leanVM's test signature. A number that changes
fails it. A transaction that calls `verify` with any of the three takes 123,800 gas, which is
the floor of its calldata.

| | Two layers | One tree |
| --- | --- | --- |
| Signature | 2404 bytes | 1556 bytes |
| Keccak calls | 172, for 7.6k gas | 93, for 4.1k gas |
| `verify` at leaf 0 | 20,447 gas | 11,350 gas |
| `verify` at the other two | 22,682 to 22,865 gas | 13,592 and 13,696 gas |

The gas of a signature that verifies depends on its leaf and on the digits of its digest, and
on nothing else. `test/GasModelConformance.sol` has a model of it, and a test that the model
gives the gas of each of the 233 cases that verify, to the unit. The numbers of the unrolled
verifier are in `test/UnrolledVerifier.t.sol`:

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

The verifier of sys-asm has one loop for the path, with the same code on both sides and at
every level, and no code for index zero. So its gas doesn't depend on the leaf, and its model
is one number and the chains. `test/SysAsmWrapper.t.sol` has it for each build, with the same
tests:

| Build | Every chain at digit 2 or 3 | The bound |
| --- | --- | --- |
| `leanxmss_test` | 17,023 gas | 17,052 gas |
| `leanxmss_builder_test`, `leanxmss_validator_test` | 18,917 gas | 18,946 gas |

A chain at digit 0 takes 21 gas off and one at digit 1 adds 1, so the bound is with 29 chains
at digit 1. The builds with offsets pay 1,894 gas more for the fill of their memory and the
check of it. Over the 24,576 signatures of the sweep the first build takes 16,731 to 17,021
gas, at every leaf alike, and the unrolled verifier 11,280 to 13,814.

A contract has the same verifier, so a proof of possession costs it about 17k gas to verify,
where the unrolled verifier takes 11.4k at leaf 0. The geas is 714 bytes of a contract, and it
has no code that only leaf 0 runs.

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
python3 scripts/reference-mutants.py
python3 scripts/bytecode-mutants.py
forge fmt
```
