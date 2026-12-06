#!/usr/bin/env python3
"""Runs the mutants of the two registration contracts of sys-asm on the tests of sys-asm.

    contracts/scripts/contract-mutants.py <path to sys-asm> [--update] [--only <role>] [--jobs <n>]
        [--show <regex>]

The contracts are what gets deployed, and the wrappers that test/SysAsmWrapper.t.sol runs are
other programs around the same verifier. A contract only gives the verifier leaf 0, so no
request can show what its copy of the verifier does at another leaf, and the proofs of the
vectors are too few to take every chain at every digit. So the two are judged apart:

  - The instructions of the verifier are judged in the build of the wrapper with the offsets of
    the contract, by scripts/bytecode-mutants.py. This script finds them in the contract by
    matching the two programs, and fails unless they are the whole verifier of the build, the
    same instructions but for where their jumps go.
  - Every other instruction of the contract gets mutants here: the size of a request, the check
    of the leaf, the message of a proof, the offsets that the verifier gets, the fee and the
    queue. scripts/evm_mutants.py makes them, and its header says what a mutant is.

So an instruction of a contract is either matched or mutated, and none is left out by hand.

The judge is the test contract of sys-asm for each contract, PQValidatorRegistrationTest or
PQBuilderRegistrationTest, at the commit of test/sys-asm/COMMIT. It takes the runtime under test
from an environment variable. A mutant is caught when a test fails, and the script runs forge
for each mutant, on more tests each time: a few that most mutants fail, the others that take
under a second, the long ones, and last the fuzz tests for 5,000 runs where they have 256. The
fuzz tests run with a fixed seed, so a run gives what the run before gave.

The mutants that no test fails are the survivors, and test/sys-asm/contract-mutants.toml lists
them. Each one has the end `same`, with the reason why it is the same program for every call
that the contract can get. A survivor that isn't the same program is a test that sys-asm
lacks, and it stays without an end until sys-asm has the test.

The script fails unless the survivors are the listed ones. --update writes the list again: it
keeps the ends of the entries that are still survivors, and a new one gets no end, which fails
until someone gives it one. --only runs the mutants of one contract, on --jobs forges at a time,
and --show prints the tests that fail on each mutant whose name the expression matches.

The checkout needs the submodules of sys-asm and forge. Nothing is written to it but the build
of its tests.
"""
import argparse
import difflib
import hashlib
import json
import os
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from evm_mutants import (  # noqa: E402
    JUMP, JUMPI, around, entries_of, fail, instructions, jump_targets, mutants_of, mutated, read_list,
    write_list,
)

CONTRACTS = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ROLES = ["validator", "builder"]
LIST = "test/sys-asm/contract-mutants.toml"
# The ends that a survivor can have.
ENDS = ["same"]
# The tests that a mutant runs on, a tier at a time, until one fails: what `forge test` gets to
# pick them, and the runs of the fuzz tests if they aren't the ones of sys-asm. The first tier
# is the few tests that most mutants fail. A pattern is matched with the name of a test and the
# parenthesis that follows it.
FIRST = r"^test(EveryEntry|Request|RequestSize|InvalidRequest|SystemCallWithInput|ExcessBelowPreFork)\("
LONG = "testChangedBit|testFuzz|testFee|testFirstSystemCall"
TIERS = [
    (["--match-test", FIRST], None),
    (["--no-match-test", f"{FIRST}|{LONG}"], None),
    (["--match-test", LONG], None),
    (["--match-test", "testFuzz"], 5000),
]
SEED = "0x6c65616e584d5353"
# The opcodes that take and leave as many words as each other, among the ones of the contracts.
CLASSES = [
    ["add", "mul", "sub", "div", "lt", "gt", "eq", "and", "or", "xor", "byte", "shl", "shr", "keccak256"],
    ["iszero", "not"],
    ["calldataload", "mload", "sload"],
    ["push0", "calldatasize", "msize", "callvalue", "caller", "chainid"],
    ["mstore", "mstore8", "sstore"],
    ["calldatacopy", "codecopy", "mcopy"],
    ["return", "revert", "log0"],
]
HEADER = [
    "# The mutants of the two registration contracts of sys-asm that no test of sys-asm fails,",
    "# which scripts/contract-mutants.py checks. Its header says which instructions get mutants",
    "# and what the judge is.",
]


def runtime_of(role):
    return f"pq_{role}_registrations"


def read_code(name):
    with open(os.path.join(CONTRACTS, "test/sys-asm", name, "main.hex")) as file:
        text = file.read().strip()
    return bytes.fromhex(text), hashlib.sha256(text.encode()).hexdigest()


def tokens(code):
    """The instructions of a runtime as they compare between two programs: the opcode and what
    it pushes. The push of the target of a jump is how many instructions away the target is,
    whatever its size: a label below 256 is pushed in one byte and another one in two."""
    listed = instructions(code)
    targets = jump_targets(listed)
    place_of = {offset: place for place, (offset, _, _) in enumerate(listed)}
    found = []
    for place, (_, opcode, pushed) in enumerate(listed):
        if place in targets:
            found.append(("target", place_of[int.from_bytes(pushed)] - place))
        else:
            found.append((opcode, pushed))
    return listed, found


def verifier_in(role):
    """Where the verifier is in a contract, as the offsets of its first byte and of the byte
    after it. It is the longest run of instructions that the contract has in common with the
    build of the wrapper for it, and it has to have every hash of that build."""
    contract, _ = read_code(runtime_of(role))
    build, _ = read_code(f"leanxmss_{role}_test")
    (mine, a), (theirs, b) = tokens(contract), tokens(build)
    match = difflib.SequenceMatcher(None, a, b, autojunk=False).find_longest_match()
    keccak = 0x20
    inside = sum(1 for _, opcode, _ in theirs[match.b : match.b + match.size] if opcode == keccak)
    hashes = sum(1 for _, opcode, _ in theirs if opcode == keccak)
    if inside != hashes or hashes == 0:
        fail(f"the {role} contract has {inside} of the {hashes} hashes of the verifier of its build")
    start = mine[match.a][0]
    end = mine[match.a + match.size][0] if match.a + match.size < len(mine) else len(contract)
    there = theirs[match.b][0]
    print(
        f"{runtime_of(role)}: the verifier is the {end - start} bytes from {start:#06x}, which the build "
        f"leanxmss_{role}_test has from {there:#06x}: {match.size} instructions, {hashes} hashes"
    )
    return start, end


def failed_tests(checkout, role, code, tier):
    """The tests of a tier that fail on a runtime, which is hex after `0x`."""
    picked, runs = TIERS[tier]
    contract = f"PQ{role.capitalize()}RegistrationTest"
    # One thread for each forge: the script runs as many of them as the machine has cores.
    command = ["forge", "test", "--match-contract", f"^{contract}$", "--fuzz-seed", SEED, "--json"]
    command += ["--threads", "1"]
    env = dict(os.environ, **{f"PQ_{role.upper()}_REGISTRATIONS_RUNTIME": code})
    if runs:
        env["FOUNDRY_FUZZ_RUNS"] = str(runs)
    command += picked
    run = subprocess.run(command, cwd=checkout, env=env, capture_output=True, text=True)
    try:
        report = json.loads(run.stdout[run.stdout.index("{") :])
        results = report[next(name for name in report if name.endswith(f":{contract}"))]["test_results"]
    except (ValueError, StopIteration, KeyError):
        fail(f"forge test gave no report for {contract}:\n{run.stdout[-2000:]}{run.stderr[-2000:]}")
    if not results:
        fail(f"no test of {contract} ran")
    # The test of the constructor is skipped when the runtime comes from the variable.
    return sorted(name.split("(")[0] for name, result in results.items() if result["status"] == "Failure")


def judged(checkout, role, code):
    """The tests of the first tier that catches a runtime, or none."""
    for tier in range(len(TIERS)):
        failed = failed_tests(checkout, role, "0x" + code.hex(), tier)
        if failed:
            return failed
    return []


def main():
    parser = argparse.ArgumentParser(
        usage="contract-mutants.py <path to sys-asm> [--update] [--only <role>] [--jobs <n>] [--show <regex>]"
    )
    parser.add_argument("checkout")
    parser.add_argument("--update", action="store_true")
    parser.add_argument("--only", choices=ROLES)
    parser.add_argument("--jobs", type=int, default=os.cpu_count())
    parser.add_argument("--show")
    args = parser.parse_args()
    checkout = os.path.abspath(args.checkout)

    with open(os.path.join(CONTRACTS, "test/sys-asm/COMMIT")) as file:
        commit = file.read().strip()
    head = subprocess.run(["git", "-C", checkout, "rev-parse", "HEAD"], capture_output=True, text=True)
    if head.stdout.strip() != commit:
        fail(f"{checkout} isn't at {commit}, the commit of test/sys-asm/COMMIT")
    build = subprocess.run(["forge", "build"], cwd=checkout, capture_output=True, text=True)
    if build.returncode != 0:
        fail(f"the tests of sys-asm don't compile:\n{build.stdout}{build.stderr}")

    roles = [args.only] if args.only else ROLES
    codes, hashes, mutants = {}, {}, {}
    for role in ROLES:
        name = runtime_of(role)
        codes[name], hashes[name] = read_code(name)
    path = os.path.join(CONTRACTS, LIST)
    listed_hashes, reasons, ends = read_list(path)
    if not args.update and listed_hashes != hashes:
        fail(f"{LIST} is for other bytecode: run the script with --update, and give each new survivor an end")

    start = time.monotonic()
    did = {}
    for role in roles:
        name = runtime_of(role)
        first, last = verifier_in(role)
        mutants[name] = mutants_of(codes[name], CLASSES, lambda offset: not first <= offset < last)
        # The judge passes on the contract itself, from the variable, and fails on what isn't code.
        if judged(checkout, role, codes[name]):
            fail(f"the tests of sys-asm fail on {name} as it is")
        if failed_tests(checkout, role, "0x", 0) != ["setUp"]:
            fail("the tests of sys-asm don't fail on an empty runtime")
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            results = pool.map(lambda mutant: judged(checkout, role, mutated(codes[name], mutant)), mutants[name])
            for done, (mutant, tests) in enumerate(zip(mutants[name], results), 1):
                did[name, mutant["name"]] = tests
                if done % 500 == 0 or done == len(mutants[name]):
                    print(f"{name}: {done} of {len(mutants[name])} mutants, {time.monotonic() - start:.0f} s", flush=True)
    seconds = time.monotonic() - start

    if args.show:
        for (name, mutant), tests in did.items():
            if re.search(args.show, mutant):
                at = int(mutant.split()[0], 16)
                print(f"{name}: {mutant}: {', '.join(tests) or 'survives'}: {around(codes[name], at)}")

    wrong, survivors = [], {}
    for role in roles:
        name = runtime_of(role)
        for mutant in mutants[name]:
            if not did[name, mutant["name"]]:
                survivors[name, mutant["name"]] = mutant
        left = sum(1 for other, _ in survivors if other == name)
        print(f"{name}: {len(mutants[name])} mutants, {left} survive.")

    for (name, mutant_name), mutant in survivors.items():
        text = around(codes[name], mutant["at"])
        end, reason = ends.get((name, mutant_name), ("", ""))
        if (name, mutant_name) not in ends and not args.update:
            wrong.append(f"{mutant_name} survives in {name}, and {LIST} doesn't have it: {text}")
        elif end not in ENDS:
            wrong.append(f"{mutant_name} in {name} has no end: {text}")
        elif reason not in reasons:
            wrong.append(f"{mutant_name} in {name}: no reason {reason!r} in {LIST}")
    entries = entries_of(survivors, ends, codes)
    running = [runtime_of(role) for role in roles]
    for name, mutant_name in ends:
        if name in running and (name, mutant_name) not in survivors and not args.update:
            wrong.append(f"{mutant_name} is in {LIST} for {name}, and a test catches it now")

    if args.update:
        if args.only:
            fail("--update is for both contracts")
        write_list(path, HEADER, hashes, reasons, entries)
        print(f"wrote {LIST} with {len(entries)} entries")
    total = sum(len(mutants[name]) for name in running)
    print(f"{total} mutants in {seconds:.0f} s. {len(survivors)} survive, in {len(entries)} entries of the list.")
    if wrong:
        for line in wrong:
            print(line)
        fail(f"{len(wrong)} things are wrong with the survivors")
    print("The survivors are the listed ones, each with an end that holds.")


if __name__ == "__main__":
    main()
