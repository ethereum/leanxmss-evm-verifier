#!/usr/bin/env python3
"""Runs the mutants of the verifier with loops on the committed cases.

    contracts/scripts/reference-mutants.py [--every-case] [--only <regex>]

A mutant is test/helpers/LeanXmssReference.sol with one mistake, and
test/helpers/LeanXmssReference.mutants.toml has the table of them, with the cases of vectors/
that have to show each mistake. This script fails on a mutant that those cases don't catch, and
then a case is missing.

It writes the mutants as libraries of one file, mutants/test/LeanXmssMutants.t.sol, which git
ignores, with a test for each one that replays the cases on it. `forge test` builds and runs
them with mutants/ as its test directory, so no other build or test sees that file. The replay
is `LeanXmssMutantReplay`, in test/helpers/LeanXmssMutants.sol.

A mutant runs on the families of the cases that its row names, and on every case when its row
says that none catches it. The verifier itself runs on every case too.

It fails on:
  - a text to replace that the verifier doesn't have exactly once,
  - a mutant that doesn't compile, that runs out of gas, or whose test fails,
  - the verifier with another answer than a case says,
  - a mutant that the cases of an entry of its row don't catch, or one that a case catches
    where its row says that none can.

--every-case runs each mutant on every case, which takes 8 times the CPU time. It prints every
case that catches each mutant, and the rejected cases that no mutant accepts.
--only runs the mutants whose name the expression matches.
"""
import argparse
import json
import os
import re
import subprocess
import sys
import time
import tomllib

CONTRACTS = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
VERIFIER = "test/helpers/LeanXmssReference.sol"
TABLE = "test/helpers/LeanXmssReference.mutants.toml"
CASES = "../vectors/cases.json"
# What the script writes, and where forge builds it.
OUT = "mutants"
TEST = f"{OUT}/test/LeanXmssMutants.t.sol"
LIBRARY = "LeanXmssReference"
# The verifier with no change, which has to give the output of every case.
UNCHANGED = "unchanged"
# The verifier takes 600M gas for every case, and a mutant with two replacements up to twice
# that, which is more than the 2^30 that a test has by default.
GAS_LIMIT = 20_000_000_000
# The tests of a contract, so that no contract has the code of every mutant.
TESTS_PER_CONTRACT = 32

# The fields of a row of the table, besides `each`.
FIELDS = {
    "name", "mistake", "accepts", "caught_by", "survives", "replace", "with", "either", "edit",
}
PLACEHOLDER = re.compile(r"\{\{(\w+)(?::(\w+))?\}\}")


def fail(message):
    sys.exit(f"reference-mutants.py: {message}")


def filled(item, values, where):
    """A string with each `{{name}}` and `{{name:format}}` replaced by its value, or the strings
    of a list or of a table."""
    if isinstance(item, list):
        return [filled(part, values, where) for part in item]
    if isinstance(item, dict):
        return {key: filled(part, values, where) for key, part in item.items()}
    if not isinstance(item, str):
        return item

    def value(match):
        name, spec = match.group(1), match.group(2) or ""
        if name not in values:
            fail(f"{where}: no value for {{{{{name}}}}}")
        return format(values[name], spec)

    return PLACEHOLDER.sub(value, item)


def instances(row):
    """The mutants of a row of the table: one, or one for each place of the lists of `each`."""
    each = row.pop("each", None)
    if each is None:
        return [row]
    sizes = {len(values) for values in each.values()}
    if len(sizes) != 1:
        fail(f"{row.get('name')}: the lists of `each` have different lengths")
    places = [{name: column[i] for name, column in each.items()} for i in range(sizes.pop())]
    return [filled(row, values, row.get("name")) for values in places]


def variants(mutant):
    """The copies of the verifier that a mutant is made of, each as its list of edits."""
    name = mutant["name"]
    if len({"with", "either", "edit"} & set(mutant)) != 1:
        fail(f"{name}: one of `with`, `either` and `edit`")
    if "edit" in mutant:
        if "replace" in mutant:
            fail(f"{name}: `replace` goes in each `edit`")
        return [[(edit["replace"], edit["with"]) for edit in mutant["edit"]]]
    if "replace" not in mutant:
        fail(f"{name}: no text to replace")
    if "with" in mutant:
        return [[(mutant["replace"], mutant["with"])]]
    if len(mutant["either"]) < 2:
        fail(f"{name}: `either` has two replacements or more")
    return [[(mutant["replace"], text)] for text in mutant["either"]]


def read_table(known):
    """The mutants of the table. `known` has every case, as `suite/family/name`."""
    with open(os.path.join(CONTRACTS, TABLE), "rb") as file:
        table = tomllib.load(file)
    mutants = [mutant for row in table.get("mutant", []) for mutant in instances(row)]
    names = [mutant.get("name", "") for mutant in mutants]
    for mutant in mutants:
        name = mutant.get("name", "")
        if not re.fullmatch(r"[a-z0-9_]+", name) or name == UNCHANGED:
            fail(f"a mutant is named {name!r}")
        if names.count(name) > 1:
            fail(f"two mutants are named {name}")
        if set(mutant) - FIELDS:
            fail(f"{name}: unknown fields {sorted(set(mutant) - FIELDS)}")
        if not mutant.get("mistake"):
            fail(f"{name}: no mistake")
        if mutant.get("accepts") not in ("more", "less"):
            fail(f"{name}: `accepts` is `more` or `less`")
        if bool(mutant.get("caught_by")) == bool(mutant.get("survives")):
            fail(f"{name}: one of `caught_by` and `survives`")
        for entry in mutant.get("caught_by", []):
            if entry.count("/") not in (1, 2) or not any(matches(entry, case) for case in known):
                fail(f"{name}: no case is named {entry}")
        mutant["variants"] = variants(mutant)
    return mutants


def mutated(source, edits, name):
    """The verifier with the edits of a mutant. Each text to replace has to be in the verifier
    exactly once, so that a change of the verifier can't leave a mutant with no mistake."""
    for old, _ in edits:
        if source.count(old) != 1:
            fail(f"{name}: the verifier has this text {source.count(old)} times, not once:\n{old}")
    text = source
    for old, new in edits:
        if text.count(old) != 1:
            fail(f"{name}: two edits change the same text:\n{old}")
        text = text.replace(old, new)
    if text == source:
        fail(f"{name}: the replacement is the text that it replaces")
    return text


def library(source, name):
    """The library of the verifier under another name, without the lines before it."""
    declared = f"library {LIBRARY} {{"
    return source[source.index(declared) :].replace(declared, f"library {name} {{", 1)


def harness(name, libraries):
    accepted = " || ".join(f"{lib}.verify(publicKey, message, signature)" for lib in libraries)
    return f"""contract Harness_{name} {{
    function verify(bytes32 publicKey, bytes32 message, bytes calldata signature)
        external
        pure
        returns (bool)
    {{
        return {accepted};
    }}
}}
"""


def test(name, families):
    """The test of a mutant, which replays the cases of `families` on it."""
    listed = "".join(f'        families[{i}] = "{family}";\n' for i, family in enumerate(families))
    return (
        f"    function test_{name}() public {{\n"
        f"        string[] memory families = new string[]({len(families)});\n{listed}"
        f"        replay(address(new Harness_{name}()), families);\n"
        f"    }}\n"
    )


def families(mutant, every_case):
    """The families that a mutant runs on, each as `suite/family`. None is every case."""
    if every_case or "survives" in mutant:
        return []
    named = ["/".join(entry.split("/")[:2]) for entry in mutant["caught_by"]]
    return list(dict.fromkeys(named))


def write_tests(mutants, source, every_case):
    """The file with the mutants, their harnesses and their tests."""
    parts = [
        "// SPDX-License-Identifier: MIT\n"
        "// Written by scripts/reference-mutants.py, which runs it. Not for `forge test`.\n"
        "pragma solidity 0.8.38;\n\n"
        'import {LeanXmssMutantReplay} from "../../test/helpers/LeanXmssMutants.sol";\n'
        f'import {{{LIBRARY}}} from "../../{VERIFIER}";\n',
        harness(UNCHANGED, [LIBRARY]),
    ]
    tests = [test(UNCHANGED, [])]
    for mutant in mutants:
        name = mutant["name"]
        libraries = [f"Mutant_{name}_{i}" for i in range(len(mutant["variants"]))]
        for lib, edits in zip(libraries, mutant["variants"]):
            parts.append(library(mutated(source, edits, name), lib))
        parts.append(harness(name, libraries))
        tests.append(test(name, families(mutant, every_case)))
    for start in range(0, len(tests), TESTS_PER_CONTRACT):
        body = "".join(tests[start : start + TESTS_PER_CONTRACT])
        number = start // TESTS_PER_CONTRACT
        parts.append(f"contract MutantsTest{number} is LeanXmssMutantReplay {{\n{body}}}\n")
    path = os.path.join(CONTRACTS, TEST)
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w") as file:
        file.write("\n".join(parts))


def run_tests(cases):
    """Builds and runs the tests. Returns what each one logged and how many cases it ran on,
    by the name of its mutant."""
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
        fail(f"a mutant doesn't compile:\n{build.stdout}{build.stderr}")
    # The report only has the logs of a test from -vv on.
    run = subprocess.run(["forge", "test", "--json", "-vv"], **forge)
    try:
        report = json.loads(run.stdout[run.stdout.index("{") :])
    except ValueError:
        fail(f"forge test gave no report:\n{run.stdout}{run.stderr}")
    logs, replayed = {}, {}
    for contract in report.values():
        for function, result in contract["test_results"].items():
            name = function.removeprefix("test_").removesuffix("()")
            if result["status"] != "Success":
                fail(f"the test of {name} failed: {result.get('reason')}")
            # The last line says that the replay ran, and on how many cases.
            *logs[name], last = result["decoded_logs"] or [""]
            if not re.fullmatch(rf"replayed [0-9]+ [0-9]+ {cases}", last):
                fail(f"the test of {name} didn't replay the cases: {last!r}")
            replayed[name] = [int(number) for number in last.split()[1:3]]
    return logs, replayed


def answers(lines, name):
    """The cases that a mutant accepts where the verifier rejects, and the other way."""
    accepted, rejected = [], []
    for line in lines:
        what, _, case = line.partition(" ")
        if what not in ("accepts", "rejects") or case.count("/") != 2:
            fail(f"{name}: unexpected log line {line!r}")
        (accepted if what == "accepts" else rejected).append(case)
    return accepted, rejected


def name_of(case):
    """A case of `cases.json` as `suite/family/name`."""
    return f"{case['suite']}/{case['family']}/{case['path'].rsplit('/', 1)[1]}"


def matches(entry, case):
    """Whether a case, as `suite/family/name`, is one that `entry` names: a family, or the
    cases of a family whose name starts with the third part of the entry."""
    parts = entry.split("/")
    suite, family, name = case.split("/")
    return parts[:2] == [suite, family] and (len(parts) == 2 or name.startswith(parts[2]))


def shown(cases):
    names = [case.split("/")[2] for case in cases]
    if len(names) > 4:
        names = names[:3] + [f"and {len(names) - 3} more"]
    return ", ".join(names)


def judge(mutant, accepted, rejected, ran, every_case):
    """Prints what catches a mutant, and returns what is wrong with it."""
    more = mutant["accepts"] == "more"
    print(f"{mutant['name']}: {mutant['mistake']}")
    print(
        f"    on {ran} cases: accepts {len(accepted)} that are rejected, "
        f"rejects {len(rejected)} that verify"
    )
    if "survives" in mutant:
        if accepted or rejected:
            return [f"its row says that no case catches it: {shown(accepted + rejected)}"]
        return []
    wrong = []
    catching = accepted if more else rejected
    for entry in mutant["caught_by"]:
        caught = [case for case in catching if matches(entry, case)]
        print(f"    {entry}: {shown(caught) if caught else 'no case'}")
        if not caught:
            what = "is rejected and that it accepts" if more else "verifies and that it rejects"
            wrong.append(f"no case of {entry} {what}")
    if every_case:
        for case in accepted:
            print(f"    accepts {case}")
        if not more or len(rejected) <= 4:
            for case in rejected:
                print(f"    rejects {case}")
    return wrong


def main():
    parser = argparse.ArgumentParser(usage="reference-mutants.py [--every-case] [--only <regex>]")
    parser.add_argument("--every-case", action="store_true")
    parser.add_argument("--only")
    args = parser.parse_args()

    with open(os.path.join(CONTRACTS, VERIFIER)) as file:
        source = file.read()
    with open(os.path.join(CONTRACTS, CASES)) as file:
        listed = json.load(file)["cases"]
    known = [name_of(case) for case in listed]
    table = read_table(known)
    # Every mutant is checked against the verifier, whichever ones run.
    for mutant in table:
        for edits in mutant["variants"]:
            mutated(source, edits, mutant["name"])
    mutants = [m for m in table if not args.only or re.search(args.only, m["name"])]

    start = time.monotonic()
    write_tests(mutants, source, args.every_case)
    logs, replayed = run_tests(len(known))
    seconds = time.monotonic() - start

    if logs.get(UNCHANGED) != [] or sum(replayed[UNCHANGED]) != len(known):
        fail(f"the verifier gives another answer than a case says: {logs.get(UNCHANGED)}")
    failed, accepted_by_some = {}, set()
    for mutant in mutants:
        name = mutant["name"]
        if name not in logs:
            fail(f"no test ran for {name}")
        # A mutant runs on the cases of its families but the ones with a key or a message of
        # another size.
        named = families(mutant, args.every_case)
        cases = [case for case in known if not named or case.rsplit("/", 1)[0] in named]
        if sum(replayed[name]) != len(cases):
            fail(f"{name} ran on {replayed[name]} cases, of {len(cases)}")
        accepted, rejected = answers(logs[name], name)
        accepted_by_some.update(accepted)
        wrong = judge(mutant, accepted, rejected, replayed[name][0], args.every_case)
        for line in wrong:
            print(f"    NOT CAUGHT: {line}")
        if wrong:
            failed[name] = wrong

    if args.every_case and not args.only:
        rejected = [name_of(case) for case in listed if case["fails"]]
        never = [case for case in rejected if case not in accepted_by_some]
        print(f"\n{len(never)} of the {len(rejected)} rejected cases are accepted by no mutant:")
        for case in never:
            print(f"    {case}")

    copies = sum(len(mutant["variants"]) for mutant in mutants)
    print(
        f"\n{len(mutants)} mutants of {len(table)}, in {copies} copies of the verifier, "
        f"{seconds:.0f} s. The verifier ran on {replayed[UNCHANGED][0]} of the {len(known)} cases: "
        f"the others have a key or a message that isn't 32 bytes."
    )
    if failed:
        for name, wrong in failed.items():
            for line in wrong:
                print(f"{name}: {line}")
        fail(f"{len(failed)} mutants aren't caught as the table says")
    print("Each one is caught as the table says.")


if __name__ == "__main__":
    main()
