# Proofs

This directory proves, in Lean 4, that the deployed bytecode of `PQProofOfPossession` does exactly
what the contract is supposed to do: it returns 1 for a valid proof of possession and reverts for
everything else. The proof runs the real bytes inside EthLib's formal model of the EVM, so it is a
statement about the code that `forge build` produces, not about a hand-written model of it.

No proof contains `sorry`. Each top theorem rests only on Lean's three standard axioms.

## Why this exists

The verifier is 14,186 bytes of generated, unrolled EVM code. Loops are spelled out, memory
addresses are fixed, and the whole hash-based signature check is laid flat. Registration contracts
call it and trust the single word it returns.

A test can only try finitely many inputs. Two mistakes would both be costly:

- a wrong **1** registers a key whose signature does not actually verify;
- a wrong **revert** blocks a registration that should have gone through.

A proof closes the gap a test cannot: it quantifies over *every* calldata at once.

## The one idea

State a single theorem about the literal bytes and discharge it by executing them in EthLib's EVM
semantics. Everything generic — opcode rules, Keccak over memory, gas accounting, code at large
offsets — lives in EthLib. This directory keeps only what is specific to this contract.

The central theorem is `answers` (`Main.lean`). In words:

> For every fork from Fusaka, every caller, value and calldata, starting from the first byte with
> enough gas, the frame halts and returns the word 1 **if and only if** the calldata is a proof of
> possession sent with no value; otherwise it reverts with no output. Either way it changes no
> state and writes no log.

The "if and only if" is the heart of the statement: it rules out both failure modes at once.

## What a call does

```mermaid
flowchart TD
    A[call enters at byte 0] --> B{value == 0?}
    B -- no --> R[revert, no output]
    B -- yes --> C{calldata == 2484 bytes?}
    C -- no --> R
    C -- yes --> D{leaf index == 0?}
    D -- no --> R
    D -- yes --> E[hash M = keccak256 of DOMAIN, chain id, BLS key, XMSS key]
    E --> F[verifier: replay the hash chains and Merkle path]
    F --> G{signature accepted?}
    G -- yes --> O[return the word 1]
    G -- no --> R
```

`M` is the message the signature must sign. A proof of possession is exactly
`bls_pubkey (48) ‖ xmss_pubkey (32) ‖ signature (2404)`, at leaf 0, whose signature EthLib's
`verify` accepts for that `M`.

## How the proof is laid out

```mermaid
flowchart BT
    subgraph gen [Generated from the build, checked by CI]
        Code[Code.lean: the 14,186 bytes as one number]
        Block[Block.lean, ChainBlocks*, Path*: the verifier's bytes, relocatable]
    end
    subgraph spec [Specification]
        Spec[Spec.lean: what a proof of possession is, over EthLib's leanXMSS]
    end
    subgraph once [Proved once]
        VerifierAt[VerifierAt: the verifier at any base returns 1 iff accepted]
    end
    Block --> VerifierAt
    Spec --> Main
    VerifierAt --> Main[Main.lean: answers, the contract]
    VerifierAt --> Harness[Harness.lean: harnessAnswers, the library theorem]
    Code --> Main
```

Three kinds of file:

- **Specification** (`Spec.lean`): `DOMAIN`, the message `M`, the calldata layout, and
  `IsProofOfPossession` — the predicate the theorem is stated against.
- **The verifier, proved once** (`Verifier.lean`, `Library.lean`, `VerifyMain.lean`,
  `VerifierSpec.lean`, the `Chain*` and `Path*` files, `Bridge.lean`): the hash-chain and
  Merkle-path check, shown to equal EthLib's `verify`.
- **The two dispatchers** (`Dispatch.lean`, `Index.lean`, `Message.lean`, `Verify.lean`,
  `Body.lean`, `HarnessDispatch.lean`): the code around the verifier that reads the calldata,
  guards it, hashes `M`, and returns or reverts.

## Prove once, instantiate twice

The same verifier appears in two places: in the real contract at byte `0x132`, and in a tiny
harness contract at byte `0x67`. The bytes are identical except for the jump targets, which differ
only by the offset where the verifier sits.

```mermaid
flowchart LR
    subgraph C [PQProofOfPossession]
        CP[prologue] --> CV["verifier at base 0x132"]
    end
    subgraph H [harness]
        HP[prologue] --> HV["verifier at base 0x67"]
    end
    CV -. same bytes, jump targets shifted by base .-> HV
```

So the verifier is proved once over *any* code that holds it from a base, with its jump targets
moved by that base (`VerifierCode code base`). A single Lean kernel check at each base turns that one
proof into the two concrete instances. The harness exists only to state the library theorem —
`LeanXmss.verify` computes EthLib's `verify` for every key, message, signature and leaf index —
without the noise of the contract's own dispatcher.

## What is proved, and what is trusted

**Proved** (no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound`):

- `answers` (`Main.lean`): the deployed contract, from its first byte.
- `verifierAtCode` (`Verifier.lean`): the verifier at any code that holds it; `verifierAt` and
  `harnessVerifierAt` are its two instances.
- `harnessAnswers` (`Harness.lean`): the harness, so the library theorem holds at every leaf index.

**Trusted**:

- EthLib's EVM semantics and leanXMSS at the commit pinned in `lakefile.lean`, and the Lean kernel.
- That `Code.lean` and `HarnessCode.lean` hold the bytes `forge build` produces. CI rebuilds both
  and fails on any difference (`scripts/generate-code.py --check`, with the SHA-256 of each code).
- The other generated files need no trust: the kernel checks them, and CI checks that they are what
  the scripts write.

**Assumed by the theorems** (stated, not proved):

- A fork from Fusaka, whose execution layer is Osaka — the compiler's target.
- Calldata below `2^256` bytes, the range in which `CALLDATASIZE` does not wrap. No chain can carry
  that much.
- Gas at least the stated bound. Below it, the theorems say nothing; callers forward all their gas,
  so a loose bound costs nothing.

**Not covered**: the two-dimensional gas meter of EIP-8037 from Glamsterdam (the theorems use
EthLib's one-counter model, tracked in ethereum/EthLib#4788); the callers of the verifier; and the
off-chain signature generator.

## Build and check

From this directory, with the pinned EthLib and its Mathlib cache in place:

```bash
lake build --wfail
```

A clean build takes about five and a half minutes on four cores and peaks near 7.5 GB, within a
16 GB CI runner. The generators are checked separately against the compiled contracts:

```bash
python scripts/generate-code.py --check
python scripts/generate-block.py --check
python scripts/generate-chains.py --check
python scripts/generate-paths.py --check
```

To confirm the axiom base of a theorem, add `#print axioms answers` to `Main.lean` and build: it
must print only `propext`, `Classical.choice`, and `Quot.sound`.
