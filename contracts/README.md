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
include `src/common/leanxmss.eas`, a verifier that only verifies at the reserved leaves of a key.
They are its first ones, as many as `XMSS_RESERVED_LEAVES` in the consensus specs, and
`reservedLeaves` in `test/vectors/leanxmss_pop.json` has the number the tests run with. A proof
has to be at leaf 0, and each contract checks that itself, before it runs the verifier. The
verifier also verifies at the other reserved leaves, which another system contract might use.

sys-asm tests that verifier with vectors from this repository, which its
`scripts/pq_vectors.sh <path to leanxmss-evm-verifier>` copies: the proofs of possession in
`test/vectors/leanxmss_pop.json`, the cases at leaf 0 in `test/vectors/leaf0/verify`, and leanVM's
`verify` cases in `test/vectors/leanvm`, with the `COMMIT` of leanVM they come from. The cases
for the other reserved leaves are in four more directories of `test/vectors`: `leaf_last`,
`leaf_mixed`, `reserved` and `index_check`. In the other direction, `scripts/copy-wrapper.sh`
copies the bytecode of that verifier here, behind a test wrapper, and
`test/LeanXmssWrapper.t.sol` runs it against the Solidity verifier with loops.
[The verifier](#the-verifier) has more on the cases and on the wrapper.

## The proof of possession

The proof is a signature at leaf 0 of
`M = keccak256(DOMAIN ‖ chain_id ‖ bls_pubkey ‖ xmss_pubkey)`, which binds the XMSS key to one
BLS key on one chain. Leaf 0 is the one EIP-8450 reserves for proofs of possession, and a leaf
must not sign two different messages (issue #2), so a key goes with one BLS key on one chain.
leanXMSS is specified in leanVM, in the note of
[`doc/lean_xmss`](https://github.com/leanEthereum/leanVM/tree/main/doc/lean_xmss) and its statement
[`formal/Statement/LeanXmss.lean`](https://github.com/leanEthereum/leanVM/blob/main/formal/Statement/LeanXmss.lean);
[`xmss/`](../xmss/) has the commit this repository follows and the proof-of-possession format.

A builder request is `bls_pubkey (48) ‖ xmss_pubkey (32) ‖ signature (2404)`. A validator request
has 32 more bytes of `pq_data` before the signature, which the proof doesn't sign.

`test/ProofOfPossession.t.sol` checks that the proofs from the generator in [`xmss/`](../xmss/)
are what they say, on both Solidity verifiers. Three of them sign `M` at leaf 0. The others are
what a registration must reject:

- `leafOne`, `lastReservedLeaf` and `leafPowersOfTwo` sign the `M` of the first proof at other
  reserved leaves: leaf 1, the last one, and each leaf `2^k`. The verifier of sys-asm accepts
  them, so it is the contract's check of the leaf that rejects them. A check that left out a bit
  of the index would accept the signature of `leafPowersOfTwo` at that bit.
- `notReservedLeaf` signs that `M` at the first leaf that isn't reserved, where the verifier
  rejects too.
- `noDomain` signs the message without the domain, at leaf 0.

sys-asm tests its registration contracts with the same proofs.

## The verifier

`src/LeanXmss.sol` is generated. `scripts/generate-verifier.py` writes it from
`scripts/LeanXmss.sol.template`, and CI fails if the file isn't what the script writes.

```sh
python3 scripts/generate-verifier.py
```

A verification runs 172 Keccak calls, which cost 7.6k gas. A verifier written with loops spends
another 36k around them, on counters, shifts, computed offsets and stack moves. The generated one
spends 12.7k:

- The chains and the levels of a Merkle path are unrolled, one block each, so every offset and
  mask is a constant.
- It works at fixed memory addresses, and copies each layer of the signature to one of them. If
  the caller has allocated memory there, it saves it and puts it back.
- A path at index zero, which both paths of a proof of possession are, has its own code: every
  node is a left child, and only the level changes in its address.

`test/helpers/LeanXmssReference.sol` is the verifier with loops, which is easier to read against
the spec. `test/LeanXmss.t.sol` runs leanVM's cases on both. `test/LeanXmssReference.t.sol`
checks the generated one against it on signatures it builds without a secret key, from random
chain values and siblings, under the root the reference reaches:

- Signatures that verify, at 16 leaf indices and then at random ones, so with other digits each
  time. The fixed ones go over those indices more than once, and together they take every chain
  at each of its four digits, in both layers, so every branch of the unrolled chains runs on a
  signature that verifies.
- Signatures that verify at three fixed leaves, with random bytes in the whole of their
  randomizers: leaf 0, the last reserved leaf and a reserved leaf between them. At each leaf,
  four of them have each digit at the last two chains.
- Signatures that only the codeword check rejects, at the same three leaves, where one digest is
  off by a single bit past its 58th digit, or by one in its sum.
- Signatures that leanVM signed under eight keys, at reserved leaves and past them.
- Changed bits in valid cases: leanVM's, the proofs of possession from [`xmss/`](../xmss/), the
  fixed signatures at leaf 0 and 16 of the ones that leanVM signed at reserved leaves.
- Memory that the caller allocated, which `verify` has to leave as it was.

The fixed cases are also files, 66 at each of the three leaves, in `test/vectors/leaf0/verify`,
`test/vectors/leaf_last/verify` and `test/vectors/leaf_mixed/verify`: one `data.yaml` per case in
the format of leanVM's `verify` cases, with a `format.md` that says what each kind covers. They
are for a verifier that only verifies at the reserved leaves. Only two of leanVM's cases are at
one, leaf 0, so such a verifier rejects the rest before most of its checks run. At leaf 0 every
node of a path is a left child and the index in the addresses is zero, which is why the cases
are also at two other leaves. sys-asm copies the cases for the tests of the verifier that its
registration contracts include. A test fails when a file isn't the one it builds, and writes
the ones at leaf 0 again with:

```sh
LEANXMSS_WRITE_VECTORS=true forge test --match-test test_LeafZeroCasesAreCommitted
```

The two other leaves depend on the number of reserved leaves, so the randomizers of their cases
are in the files and nowhere else. Writing those files searches for them, which takes more gas
than a test has:

```sh
LEANXMSS_WRITE_VECTORS=true FOUNDRY_GAS_LIMIT=200000000000 forge test --match-test CasesAreCommitted
```

A digest is a codeword about once in a million tries, so a random signature takes about 300M gas
to build. `forge test` builds two per fuzz test, and the `deep` profile 250, which takes several
minutes:

```sh
FOUNDRY_PROFILE=deep forge test --match-contract LeanXmssReferenceTest --fuzz-seed 1
```

`test/LeanXmssWrapper.t.sol` runs the same tests on the verifier of sys-asm, which is written in
geas and only verifies at the reserved leaves. The tests of sys-asm only replay fixed cases, so
this is where its bytecode runs on random signatures. Of every 16 signatures that verify, 12 are
at a reserved leaf: 10 at a random one, one at the first and one at the last. The other 4 are at
a leaf that isn't reserved, where the Solidity verifiers accept and the wrapper has to reject.

The bytecode is the test wrapper that sys-asm assembles around the verifier, in
`test/vectors/sys-asm/leanxmss_test/main.hex`, and `test/vectors/sys-asm/COMMIT` has the commit
it was copied from. The tests say nothing about a later commit. After any change to
`src/common/leanxmss.eas` in sys-asm, copy the wrapper again and run the long profile on it:

```sh
./scripts/copy-wrapper.sh <path to sys-asm>
FOUNDRY_PROFILE=deep forge test --match-contract LeanXmssWrapperTest --fuzz-seed 1
```

The script needs geas, the assembler that `make geas` builds in sys-asm. It assembles the wrapper
again with another mask in its check of the leaf index, for the tests below.

### The check of the leaf index

The verifier of sys-asm rejects a leaf that isn't reserved before anything else, with a mask over
the four index bytes. Past the first bottom tree of a key, from leaf 2^16 on, the code after the
mask doesn't follow the spec. A signature that verifies there is rejected with or without the
mask, so it can't show that the mask has the bits of the last two index bytes.

`test/helpers/LeanXmssSysAsmModel.sol` is a model of what that code computes from the index. With
it the tests build signatures that the code after the mask accepts, one at each leaf `2^k` for `k`
from 16 to 31. They are the 16 cases of `test/vectors/index_check/verify`, and their output is
false, since they don't verify. The tests run them on the wrapper with other masks:

- The wrapper rejects each case, and so do both Solidity verifiers.
- The wrapper that the script assembles without the mask's bits for the last two index bytes
  accepts it.
- The wrapper whose mask lacks one bit accepts the case of that bit and no other.

A fuzz test does the same at random leaves past the first bottom tree. The cases are files like
the fixed ones, and `--match-test CasesAreCommitted` writes them again too.

### Every reserved leaf

`test_EveryReservedLeaf` runs the wrapper and the verifier with loops on a signature at every
reserved leaf of one key, which leanVM signed. The signatures are 80 MB and aren't committed, so
the test only runs when it is asked to. `scripts/every-reserved-leaf.sh` signs them with the
generator in [`xmss/`](../xmss/), which takes 12 minutes on 16 cores, and runs the test. The
test prints the lowest and the highest gas that the wrapper executes in, with their leaves. A
name gives another key, so the run can be repeated under more of them. A part is one of `n`
parts of the leaves, which the script signs and runs alone, so the parts can run on different
machines:

```sh
./scripts/every-reserved-leaf.sh                # the default key
./scripts/every-reserved-leaf.sh --key <name>   # another key
./scripts/every-reserved-leaf.sh --part 3/8     # the third of 8 parts of the leaves
```

Signing takes about 3 hours of CPU time, so the workflow `every reserved leaf` runs the 8 parts
of `--part <i>/8`, each in a job of its own, which takes 1 to 5 minutes. It runs on every pull
request, under the default key, and the summary of a job has the gas of its part. A run under
another key is one that someone starts, from the Actions tab or with
`gh workflow run every-reserved-leaf.yml -f key=<name>`.

## Gas of a verification

`test/VerifyGas.t.sol` snapshots `verify` in `snapshots/verify.json`. It executes in 20,447 gas
at leaf 0, where a proof of possession is, and in up to 22,865 over leanVM's other valid vectors,
which are at other leaves.

At leaf 0 the execution depends on the digits of the two digests, and on nothing else. The
verifier runs the same 172 Keccak calls for every signature, but the tests and stores around them
depend on the digits. A chain at digit 0, 1, 2 or 3 costs 266, 203, 117 or 32 gas, and chain 0
costs 270, 208, 123 or 32. The 58 digits of a layer sum to 106, so its chains cost from 7,174 to
7,675 gas, and two signatures at leaf 0 differ by at most 1,002 gas.

The registration contracts of sys-asm verify the proof with their own code, whose chains run in
a loop. Its test wrapper, in `test/vectors/sys-asm`, executes in 26,716 gas on the vector that
takes 20,447 here, leanVM's `valid_first_leaf`. Over a signature at each of the 32,768 reserved
leaves of a key, it executes in 26,377 to 26,712 gas under one key, and in 26,400 to 26,738 under
another. The reserved leaves are in one bottom tree, so the signatures of a key have the same top
layer, and the range of a key is the one of the bottom layer and of the leaf index. A
registration also pays the calldata of the signature. Its 2404 bytes cost up to 38,464 gas, at 16
gas per nonzero byte and 4 per zero byte, and 153,856 at the calldata floor of 64 gas per byte.

## Development

Tests run on Amsterdam as Foundry 1.9.0 implements it (`hardfork` in `foundry.toml`). The
contracts are compiled for Osaka, since solc 0.8.38 targets Amsterdam only in experimental mode.

```sh
python3 scripts/generate-verifier.py   # after a change to the verifier's template or script
forge build
forge test
forge fmt
```
