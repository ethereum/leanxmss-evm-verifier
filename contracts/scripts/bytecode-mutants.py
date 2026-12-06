#!/usr/bin/env python3
"""Runs the mutants of the bytecode of sys-asm's leanXMSS verifier on the committed cases.

    contracts/scripts/bytecode-mutants.py [--update] [--only <build>] [--show <regex>]

A mutant is a build of test/sys-asm with one change, made on its bytes: a bit of the constant of
a push, an opcode replaced by another one of the same shape, or a JUMPI that never or always
jumps. scripts/evm_mutants.py makes them, and its header says how.

The three builds of the verifier run on the 755 cases of vectors/, the ones that verify first,
and the wrapper of the codeword check on digests of every sum. A mutant is caught when it
answers an input otherwise than the build: it returns the word 1 where the build reverts, or
the other way, or it takes all its gas, or reverts with data. `SysAsmMutantReplay`, in
test/helpers/SysAsmMutants.sol, is the replay.

The mutants that no input catches are the survivors, and test/sys-asm/mutants.toml lists them,
each with the end that it got and the reason that says why:

  - `same`: it is the same program. It gives the answer of the build for every input.
  - `guard`: it is in the check that a build with offsets makes of the memory, after the
    verifier. That check passes for every input, since the verifier writes no memory past the
    end that it declares, so no input shows a change in it.
  - `offsets`: it survives in the first build alone, and writes memory past that end. The script
    checks that the same change of the same instruction is caught in the two builds with
    offsets, which is what their check of the memory is for.

A survivor with none of them is a missing case. An instruction that no input runs is a survivor
too, so the list is also what the cases cover of the bytecode.

The script fails unless the survivors are the listed ones, each with an end that holds. The
list has the hash of each build, and --update writes it again for the bytecode that is there:
it keeps the ends of the entries that are still survivors, and a new one gets no end, which
fails until someone gives it one. --only runs the mutants of one build, and --show prints what
each mutant did whose name the expression matches, with the instructions around its change.

It writes the tests to mutants/bytecode/, which git ignores, and forge builds and runs them with
that as its test directory, so no other build or test sees them.
"""
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from evm_mutants import around, entries_of, fail, mutants_of, read_list, twin, write_list  # noqa: E402

CONTRACTS = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BUILDS = ["leanxmss_test", "leanxmss_builder_test", "leanxmss_validator_test"]
CODEWORD = "leanxmss_codeword_test"
LIST = "test/sys-asm/mutants.toml"
# The ends that a survivor can have.
ENDS = ["same", "guard", "offsets"]
OUT = "mutants/bytecode"
TEST = f"{OUT}/test/SysAsmMutants.t.sol"
# The test functions of a build, which forge runs at once, and of a contract.
PARTS = 32
TESTS_PER_CONTRACT = 8
# A survivor runs on every input, at up to 19k gas each.
GAS_LIMIT = 20_000_000_000
# The opcodes that take and leave as many words as each other, among the ones of the builds.
CLASSES = [
    ["add", "mul", "sub", "lt", "gt", "eq", "and", "or", "xor", "byte", "shl", "shr", "keccak256"],
    ["iszero", "not"],
    ["calldataload", "mload"],
    ["push0", "calldatasize", "msize"],
    ["mstore", "mstore8"],
    ["calldatacopy", "codecopy", "mcopy"],
    ["return", "revert"],
]
HEADER = [
    "# The mutants of the bytecode of sys-asm that no input catches, which",
    "# scripts/bytecode-mutants.py checks. Its header says what a mutant is and what an end is.",
]


def read_code(build):
    with open(os.path.join(CONTRACTS, "test/sys-asm", build, "main.hex")) as file:
        text = file.read().strip()
    return bytes.fromhex(text), hashlib.sha256(text.encode()).hexdigest()


def write_tests(mutants):
    """The test file, and for each test function the mutants that it runs, in the order of the
    numbers that it logs."""
    parts = [
        "// SPDX-License-Identifier: MIT\n"
        "// Written by scripts/bytecode-mutants.py, which runs it. Not for `forge test`.\n"
        "pragma solidity 0.8.38;\n\n"
        'import {SysAsmMutantReplay} from "../../../test/helpers/SysAsmMutants.sol";\n'
    ]
    order = {}
    for build, found in mutants.items():
        tests = []
        for part in range(PARTS):
            mine = found[part::PARTS]
            patched = [mutant for mutant in mine if "patch" in mutant]
            whole = [mutant for mutant in mine if "code" in mutant]
            order[f"{build}_{part}"] = patched + whole
            packed = b"".join(
                at.to_bytes(2) + bytes([len(new)]) + new for at, new in (m["patch"] for m in patched)
            )
            codes = "".join(
                f'        codes[{i}] = hex"{mutant["code"].hex()}";\n' for i, mutant in enumerate(whole)
            )
            call = (
                f'replayDigests(hex"{packed.hex()}", codes)'
                if build == CODEWORD
                else f'replay("{build}", hex"{packed.hex()}", codes)'
            )
            tests.append(
                f"    function test_{build}_{part}() public {{\n"
                f"        bytes[] memory codes = new bytes[]({len(whole)});\n{codes}"
                f"        {call};\n"
                f"    }}\n"
            )
        for start in range(0, len(tests), TESTS_PER_CONTRACT):
            body = "".join(tests[start : start + TESTS_PER_CONTRACT])
            number = start // TESTS_PER_CONTRACT
            parts.append(f"contract Mutants_{build}_{number} is SysAsmMutantReplay {{\n{body}}}\n")
    path = os.path.join(CONTRACTS, TEST)
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w") as file:
        file.write("\n".join(parts))
    return order


def run_tests(order):
    """Builds and runs the tests. Returns what each mutant did, by build and name: `survives`,
    or what it did on the first input that it answers otherwise, with the number of the input."""
    env = dict(
        os.environ,
        FOUNDRY_PROFILE="default",
        FOUNDRY_TEST=f"{OUT}/test",
        FOUNDRY_OUT=f"{OUT}/out",
        FOUNDRY_CACHE_PATH=f"{OUT}/cache",
        FOUNDRY_GAS_LIMIT=str(GAS_LIMIT),
    )
    forge = dict(cwd=CONTRACTS, env=env, capture_output=True, text=True)
    build = subprocess.run(["forge", "build"], **forge)
    if build.returncode != 0:
        fail(f"the tests don't compile:\n{build.stdout}{build.stderr}")
    # The report only has the logs of a test from -vv on.
    run = subprocess.run(["forge", "test", "--json", "-vv"], **forge)
    try:
        report = json.loads(run.stdout[run.stdout.index("{") :])
    except ValueError:
        fail(f"forge test gave no report:\n{run.stdout}{run.stderr}")
    did = {}
    for contract in report.values():
        for function, result in contract["test_results"].items():
            test = function.removeprefix("test_").removesuffix("()")
            if result["status"] != "Success":
                fail(f"the test {test} failed: {result.get('reason')}")
            mine = order.pop(test)
            build = test.rsplit("_", 1)[0]
            *lines, last = result["decoded_logs"] or [""]
            if not re.fullmatch(rf"replayed {len(mine)} [0-9]+", last) or len(lines) != len(mine):
                fail(f"the test {test} didn't replay its {len(mine)} mutants: {last!r}")
            for line in lines:
                what, number, *case = line.split()
                did[build, mine[int(number)]["name"]] = (what, int(case[0]) if case else None)
    if order:
        fail(f"no test ran for {', '.join(order)}")
    return did


def main():
    parser = argparse.ArgumentParser(usage="bytecode-mutants.py [--update] [--only <build>] [--show <regex>]")
    parser.add_argument("--update", action="store_true")
    parser.add_argument("--only", choices=BUILDS + [CODEWORD])
    parser.add_argument("--show")
    args = parser.parse_args()

    codes, hashes = {}, {}
    for build in BUILDS + [CODEWORD]:
        codes[build], hashes[build] = read_code(build)
    mutants = {build: mutants_of(codes[build], CLASSES) for build in BUILDS + [CODEWORD]}
    path = os.path.join(CONTRACTS, LIST)
    listed_hashes, reasons, ends = read_list(path)
    if not args.update and listed_hashes != hashes:
        fail(f"{LIST} is for other bytecode: run the script with --update, and give each new survivor an end")

    running = [args.only] if args.only else BUILDS + [CODEWORD]
    start = time.monotonic()
    order = write_tests({build: mutants[build] for build in running})
    did = run_tests(order)
    seconds = time.monotonic() - start

    if args.show:
        for (build, name), (what, number) in did.items():
            if re.search(args.show, name):
                at = int(name.split()[0], 16)
                print(f"{build}: {name}: {what} {'' if number is None else number}: {around(codes[build], at)}")

    wrong, survivors = [], {}
    for build in running:
        caught = dict.fromkeys(["accepts", "rejects", "halts", "other"], 0)
        for mutant in mutants[build]:
            what, _ = did[build, mutant["name"]]
            if what == "survives":
                survivors[build, mutant["name"]] = mutant
            else:
                caught[what] += 1
        left = sum(1 for other, _ in survivors if other == build)
        print(
            f"{build}: {len(mutants[build])} mutants, {left} survive. The others accept an input that "
            f"the build rejects ({caught['accepts']}), reject one that it accepts ({caught['rejects']}), "
            f"take all their gas ({caught['halts']}) or do something else ({caught['other']})."
        )

    for (build, name), mutant in survivors.items():
        text = around(codes[build], mutant["at"])
        end, reason = ends.get((build, name), ("", ""))
        if (build, name) not in ends and not args.update:
            wrong.append(f"{name} survives in {build}, and {LIST} doesn't have it: {text}")
        elif end not in ENDS:
            wrong.append(f"{name} in {build} has no end: {text}")
        elif reason not in reasons:
            wrong.append(f"{name} in {build}: no reason {reason!r} in {LIST}")
        elif end == "offsets":
            if build != BUILDS[0]:
                wrong.append(f"{name} in {build}: the end `offsets` is for a survivor of {BUILDS[0]} alone")
            for other in BUILDS[1:]:
                there = twin(codes[build], mutant, codes[other])
                if other in running and did[other, there][0] == "survives":
                    wrong.append(f"{name}: the same change isn't caught in {other}, as {there}")
    entries = entries_of(survivors, ends, codes)

    for build, name in ends:
        if build in running and (build, name) not in survivors and not args.update:
            wrong.append(f"{name} is in {LIST} for {build}, and an input catches it now")

    if args.update:
        if args.only:
            fail("--update is for every build")
        write_list(path, HEADER, hashes, reasons, entries)
        print(f"wrote {LIST} with {len(entries)} entries")
    total = sum(len(mutants[build]) for build in running)
    print(f"{total} mutants in {seconds:.0f} s. {len(survivors)} survive, in {len(entries)} entries of the list.")
    if wrong:
        for line in wrong:
            print(line)
        fail(f"{len(wrong)} things are wrong with the survivors")
    print("The survivors are the listed ones, each with an end that holds.")


if __name__ == "__main__":
    main()
