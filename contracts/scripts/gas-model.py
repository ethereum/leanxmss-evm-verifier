#!/usr/bin/env python3
"""Finds the numbers of the gas model of a verifier, which its tests have as constants.

The gas of a signature that verifies only depends on its leaf and on the digits of its digest. The model has
eight numbers: the gas at leaf 0 and at another leaf, what a right child of the path adds, and what a chain adds
at digits 0 and 1, with three more for the first chain, which the compiler lays out in another way. The digits of
a codeword sum to 133, so every such signature has the same 59 chain steps. So what a chain adds is counted
against a chain that takes the same steps at digits 2 and 3, which add nothing.

The model and its test are in test/GasModelConformance.sol, and each test contract gives its numbers. The builds
of the verifier of sys-asm have theirs in test/SysAsmWrapper.t.sol. Their path is one loop, so for them the two
leaves cost the same, a right child adds nothing and the first chain is as the others.

`test_GasOfAValidCaseIsWhatTheModelGives` checks the numbers on every case that verifies. After a change of the
verifier it fails, and this script gives the new numbers: it runs that test with LEANXMSS_PRINT_GAS, which makes
it print the gas, the leaf and the digits of each case, and solves for the eight. It fails unless they are whole
numbers that give the gas of every case.

    python3 contracts/scripts/gas-model.py [<test contract>]

The test contract is UnrolledVerifierTest unless another one is named: SysAsmWrapperTest, SysAsmBuilderOffsetsTest
or SysAsmValidatorOffsetsTest.
"""

import os
import subprocess
import sys
from fractions import Fraction

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TEST = "test_GasOfAValidCaseIsWhatTheModelGives"
NAMES = [
    "at leaf 0",
    "at another leaf",
    "a right child",
    "a chain at digit 0",
    "a chain at digit 1",
    "the first chain at digit 0",
    "the first chain at digit 1",
    "the first chain at digit 2",
]


def row(leaf, digits):
    """What each number of the model is multiplied by for a case."""
    rest = digits[1:]
    first = [int(digits[0] == digit) for digit in range(3)]
    return [int(leaf == 0), int(leaf != 0), bin(leaf).count("1"), rest.count(0), rest.count(1), *first]


def solve(rows, gas):
    """The least-squares solution of the system, with exact arithmetic."""
    size = len(NAMES)
    system = [
        [Fraction(sum(r[i] * r[j] for r in rows)) for j in range(size)]
        + [Fraction(sum(r[i] * g for r, g in zip(rows, gas)))]
        for i in range(size)
    ]
    for column in range(size):
        pivot = next((i for i in range(column, size) if system[i][column]), None)
        if pivot is None:
            sys.exit(f"the cases don't say what {NAMES[column]} costs")
        system[column], system[pivot] = system[pivot], system[column]
        system[column] = [value / system[column][column] for value in system[column]]
        for i in range(size):
            if i != column:
                system[i] = [a - system[i][column] * b for a, b in zip(system[i], system[column])]
    return [line[size] for line in system]


def main():
    contract = sys.argv[1] if len(sys.argv) > 1 else "UnrolledVerifierTest"
    command = ["forge", "test", "--match-contract", f"^{contract}$", "--match-test", TEST, "-vv"]
    out = subprocess.run(
        command, cwd=ROOT, env={**os.environ, "LEANXMSS_PRINT_GAS": "true"}, capture_output=True, text=True
    )
    cases = [line.split()[1:] for line in out.stdout.splitlines() if line.startswith("  gas ")]
    if out.returncode or not cases:
        sys.exit(out.stdout + out.stderr)
    rows = [row(int(leaf), [int(digit) for digit in digits]) for _, leaf, digits in cases]
    gas = [int(used) for used, _, _ in cases]

    model = solve(rows, gas)
    off = [g - sum(a * b for a, b in zip(r, model)) for r, g in zip(rows, gas)]
    if any(value.denominator != 1 for value in model) or any(off):
        sys.exit(f"the model doesn't give the gas of the {len(cases)} cases: it is off by up to {max(map(abs, off))}")
    for name, value in zip(NAMES, model):
        print(f"{name}: {value}")

    # The most that the chains add, over the digits with 59 steps: the first chain at each digit, and each
    # number of the other 63 chains at digits 0 and 1, with the rest of the steps at digit 2.
    zero, one = model[3], model[4]
    most = max(
        [*model[5:], 0][first] + zeros * zero + ones * one
        for first in range(4)
        for zeros in range(20)
        for ones in range(30)
        if 0 <= 59 - (3 - first) - 3 * zeros - 2 * ones <= 63 - zeros - ones
    )
    # Every node of the path a right child, or one of them if a right child costs less than a left one.
    path = (32 if model[2] > 0 else 1) * model[2]
    print(f"the bound: {model[1] + path + most}, with {most} for the chains")


if __name__ == "__main__":
    main()
