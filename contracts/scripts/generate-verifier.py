#!/usr/bin/env python3
"""Writes src/LeanXmss.sol, the leanXMSS verifier, and test/helpers/LeanXmssParts.sol, two parts of it for the tests.

The verifier is generated because its hot code is unrolled: one block per chain and one per level of the Merkle
path, each with its own constants. A loop costs about 60 gas per chain in counters, shifts and computed offsets,
which is more than the hash it runs. The comments in the generated files explain the code, and this script only
says how each constant is derived.

The codeword check and the address of a path node have no hash in them, so a test can run them on any input. The
second file has them alone, written from the text that the verifier gets.

Run it from anywhere: `python3 contracts/scripts/generate-verifier.py`. With `--check` it writes nothing and fails
if a file differs from what it would write, which is what CI runs.
"""

import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
# Each file with its template, from `contracts/`.
FILES = {
    "src/LeanXmss.sol": "scripts/LeanXmss.sol.template",
    "test/helpers/LeanXmssParts.sol": "scripts/LeanXmssParts.sol.template",
}

CHAINS = 64
LEVELS = 32
TARGET_SUM = 133
# A signature is the leaf index and then its body: the randomizer, the chain values and the siblings.
INDEX_LENGTH = 4
BODY_LENGTH = 16 + 16 * CHAINS + 16 * LEVELS
SIGNATURE_LENGTH = INDEX_LENGTH + BODY_LENGTH

# The memory layout. X, Y and Z hold the 64-byte input of a chain step that leaves position 2, 1 and 0. A step
# writes 16 bytes past its input, so Y and Z take 0x50 bytes each, and X's go over the free memory pointer.
X, Y, Z = 0x00, 0x80, 0xD0
LEAF = 0x120
BODY = LEAF + 0x20
VALUES = BODY + 16
SIBLINGS = VALUES + 16 * CHAINS
END = BODY + BODY_LENGTH

# The types of an address, in the address word (the type byte is at bit 64). A chain step's also has the position
# it leaves, times 32.
STEP = [(1 + 32 * position) << 64 for position in range(3)]
LEAF_TYPE, TREE_TYPE, DIGEST_TYPE = 2 << 64, 3 << 64, 12 << 64
# In an address word `lo` is at bits 96 to 127 and the level at bits 88 to 95.
LO, LEVEL = 96, 88
# A shift left by 8 to 24 bits moves these ones over the level, so the mask that takes bits of `lo` from the
# shifted index writes the level too. They are the 24 bits below the level.
ONES_SHIFTS = range(8, 25)
LEVEL_ONES = (1 << LEVEL) - (1 << (LEVEL - 24))
assert all((LEVEL_ONES << shift) >> LEVEL & 0xFF == 0xFF for shift in ONES_SHIFTS)

# The codeword check, which the verifier and the file of its parts both get. The masks take every second pair of
# bits and every second half of a byte. The product has the sum of the 16 bytes in the top byte of its low half,
# which is byte 16 of the word.
IS_CODEWORD = f"""\
/// Whether the digest, in the low half of `digits`, is a codeword: its {CHAINS} digits of two
/// bits sum to {TARGET_SUM}. The digits are summed in pairs, then per byte, then the bytes by a
/// product, whose byte 16 has the sum of all of them. No sum depends on the byte order,
/// and none reaches the next byte: a byte sums to 12 at most, and the 16 bytes to 192.
function isCodeword(digits) -> r {{
    let x :=
        add(
            and(digits, 0x{"33" * 16}),
            and(shr(2, digits), 0x{"33" * 16})
        )
    x := add(
        and(x, 0x{"0f" * 16}),
        and(shr(4, x), 0x{"0f" * 16})
    )
    r := eq(byte(16, mul(x, 0x{"01" * 16})), {TARGET_SUM})
}}""".split("\n")


def word(n):
    """A 16-byte constant, with its leading zeros."""
    assert 0 <= n < 1 << 128
    return f"0x{n:032x}"


def at(address):
    """A memory address."""
    return "0" if address == 0 else hex(address)


def digit_bit(chain):
    """Where the low bit of a chain's digit is in the digest, read as a big-endian number.

    The digest is a little-endian integer and chain `i` has its bits 2i and 2i + 1, so byte `i // 4` of the digest,
    which the big-endian reading puts at bit `120 - 8 * (i // 4)`.
    """
    return 120 - 8 * (chain // 4) + 2 * (chain % 4)


def chain_block(i):
    low = 1 << digit_bit(i)
    index = "0" if i == 0 else f"shl(248, {i})"

    def step(buffer, result):
        return [f"mstore({at(buffer + 0x20)}, v)", f"mstore({at(buffer + 0x30)}, {index})", result]

    return [
        f"// Chain {i}.",
        "{",
        f"let v := mload({hex(VALUES + 16 * i)})",
        f"if iszero(and(threes, {word(low)})) {{",
        f"if iszero(and(digits, {word(2 * low)})) {{",
        f"if iszero(and(digits, {word(low)})) {{",
        *step(Z, f"v := keccak256({at(Z)}, 0x40)"),
        "}",
        *step(Y, f"v := keccak256({at(Y)}, 0x40)"),
        "}",
        *step(X, f"v := keccak256({at(X)}, 0x40)"),
        "}",
        f"mstore({hex(BODY + 16 * i)}, v)",
        "}",
    ]


def lo_bytes(values):
    """Four bytes in the place of `lo`, the first one in the highest byte."""
    assert len(values) == 4
    return sum(v << (LO + 24 - 8 * j) for j, v in enumerate(values))


def node_address(level):
    """The `lo` and the level of a node's address: the statements that the expression needs, and the expression.

    `index` has the leaf index in the place of `lo`, as its little-endian bytes b0 b1 b2 b3, and the 24 ones of
    `LEVEL_ONES` below them. The `lo` of the node at `level = 8q + r` is the leaf index shifted right by that many
    bits. So its byte j has two parts, where a byte past b3 is zero:
    - `b[j+q]` without its low r bits, in the low `8 - r` bits. That is `index` shifted left by `8q - r` bits.
    - The low r bits of `b[j+q+1]`, in the high r bits. That is `index` shifted left by `8q + 16 - r` bits.

    Each part is that shift and a mask with the bits of the part in every byte that has it. The masks only have
    bits of `lo`, so no bit of the shifted index stays above it, where the parameter is. And each bit that a mask
    keeps comes from a bit of the index, so no one of `LEVEL_ONES` gets into `lo`.

    The level goes with a part that is shifted left by 8 to 24 bits. That shift brings ones over the level's byte,
    and the mask of the part gets the level's bits too. Each level below the last has such a part. At the last
    level `lo` is zero, and the address is the level alone.
    """
    q, r = divmod(level, 8)
    tag = level << LEVEL
    kept = [0xFF >> r] * (4 - q) + [0] * q
    carried = [(0xFF << (8 - r)) & 0xFF] * max(3 - q, 0) + [0] * min(1 + q, 4)
    parts = [(8 * q - r, lo_bytes(kept)), (8 * q + 16 - r, lo_bytes(carried))]
    parts = [(shift, mask) for shift, mask in parts if mask]
    for shift, mask in parts:
        kept_bits = [bit for bit in range(128) if mask >> bit & 1]
        assert all(LO <= bit < LO + 32 and LO <= bit - shift < LO + 32 for bit in kept_bits)
    if not parts:
        return [], word(tag)

    with_level = next(i for i, (shift, _) in enumerate(parts) if shift in ONES_SHIFTS)
    terms = []
    for i, (shift, mask) in enumerate(parts):
        shifted = f"shl({shift}, index)" if shift > 0 else f"shr({-shift}, index)"
        terms.append(f"and({shifted}, {word(mask | tag if i == with_level else mask)})")
    if len(terms) == 1:
        return [], terms[0]
    return [f"let high := {terms[0]}", f"let low := {terms[1]}"], "or(high, low)"


def right_child_bit(level):
    """The bit of `index` that says whether the path's node below `level` is a right child.

    It is bit `level - 1` of the leaf index, which is bit `(level - 1) % 8` of its byte `(level - 1) // 8`.
    """
    bit = level - 1
    return word(1 << (LO + 24 - 8 * (bit // 8) + bit % 8))


def path_levels(at_zero):
    out = []
    for level in range(1, LEVELS + 1):
        sibling = f"mload({hex(SIBLINGS + 16 * (level - 1))})"
        # Odd levels are built in X and even ones in Y, so a node is hashed from one buffer into the other.
        here, there = (X, Y) if level % 2 else (Y, X)
        node = "node" if level == 1 else f"keccak256({at(there)}, 0x40)"
        left, right = at(here + 0x20), at(here + 0x30)
        out.append(f"// Level {level}.")
        if at_zero:
            out += [f"mstore8({at(here + 0x14)}, {level})", f"mstore({left}, {node})", f"mstore({right}, {sibling})"]
            continue
        statements, address = node_address(level)
        store = f"mstore({at(here)}, or(tree, {address}))"
        out += ["{", *statements, store, "}"] if statements else [store]
        out += [
            f"switch and(index, {right_child_bit(level)})",
            "case 0 {",
            f"mstore({left}, {node})",
            f"mstore({right}, {sibling})",
            "}",
            "default {",
            f"mstore({left}, {sibling})",
            f"mstore({right}, {node})",
            "}",
        ]
    return out


def node_cases():
    """The cases of a switch on the level, each with the first word of the node's input and its side."""
    out = []
    for level in range(1, LEVELS + 1):
        statements, address = node_address(level)
        out += [
            f"case {level} {{",
            *statements,
            f"first := or(tree, {address})",
            f"right := iszero(iszero(and(index, {right_child_bit(level)})))",
            "}",
        ]
    return out


def indent(lines, depth):
    out = []
    for line in lines:
        if line.startswith("}"):
            depth -= 1
        out.append("    " * depth + line if line else "")
        if line.endswith("{"):
            depth += 1
    return "\n".join(out)


def render(template):
    values = {
        "IS_CODEWORD": "\n".join("    " * 3 + line for line in IS_CODEWORD),
        "CHAINS": indent(sum((chain_block(i) for i in range(CHAINS)), []), 4),
        "PATH": indent(path_levels(False), 4),
        "PATH_AT_ZERO": indent(path_levels(True), 4),
        "NODE_CASES": indent(node_cases(), 3),
        "X": at(X),
        "Y": at(Y),
        "Z": at(Z),
        "LEAF": hex(LEAF),
        "BODY": hex(BODY),
        "VALUES": hex(VALUES),
        "SIBLINGS": hex(SIBLINGS),
        "END": hex(END),
        "SAVED_LENGTH": hex(END - 0x80),
        "LEAF_LENGTH": str(32 + 16 * CHAINS),
        "INDEX_LENGTH": str(INDEX_LENGTH),
        "BODY_LENGTH": str(BODY_LENGTH),
        "SIGNATURE_LENGTH": str(SIGNATURE_LENGTH),
        "LEVELS": str(LEVELS),
        "STEP0": hex(STEP[0]),
        "STEP1": hex(STEP[1]),
        "STEP2": hex(STEP[2]),
        "LEAF_TYPE": hex(LEAF_TYPE),
        "DIGEST_TYPE": hex(DIGEST_TYPE),
        "TREE": hex(TREE_TYPE),
        "LO_MASK": word(0xFFFFFFFF << LO),
        "LEVEL_ONES": word(LEVEL_ONES),
    }
    with open(os.path.join(ROOT, template)) as f:
        text = f.read()
    for name, value in values.items():
        text = text.replace("{{" + name + "}}", value)
    assert "{{" not in text, text[text.index("{{") :][:40]
    return text


def main():
    check = sys.argv[1:] == ["--check"]
    assert check or not sys.argv[1:], "usage: generate-verifier.py [--check]"
    for output, template in FILES.items():
        text = render(template)
        path = os.path.join(ROOT, output)
        if not check:
            with open(path, "w") as f:
                f.write(text)
            continue
        with open(path) as f:
            if f.read() != text:
                sys.exit(f"{output} is out of date: run scripts/generate-verifier.py")


if __name__ == "__main__":
    main()
