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

N = 18
CHAINS = 72
LEVELS = 32
TARGET_SUM = 147
KEY_LENGTH = 2 * N
MESSAGE_LENGTH = 36
# A signature is the leaf index and then its body: the randomizer, the chain values and the siblings.
INDEX_LENGTH = 4
BODY_LENGTH = N + N * CHAINS + N * LEVELS
SIGNATURE_LENGTH = INDEX_LENGTH + BODY_LENGTH

# 28-byte domain frame prefix: BE_8(0) || BE_8(26) || "leanXMSS:n18:h32:w4v72T147", left-aligned in a word.
FRAME_BYTES = b"\x00\x1aleanXMSS:n18:h32:w4v72T147"
assert len(FRAME_BYTES) == 28
FRAME = int.from_bytes(FRAME_BYTES, "big") << 32

# Hash input lengths.
DIGEST_LENGTH = N + N + N + len(FRAME_BYTES) + MESSAGE_LENGTH + INDEX_LENGTH  # 122 (0x7a)
STEP_LENGTH = N + 22 + N  # 58 (0x3a)
LEAF_LENGTH = N + 22 + N * CHAINS  # 1336 (0x538)
NODE_LENGTH = N + 22 + 2 * N  # 76 (0x4c)

# The memory layout.
# X, Y and Z hold the 58-byte input of a chain step that leaves position 2, 1 and 0.
# Each step writes 14 bytes past its 58-byte input (mstore at +0x28 writes +0x28..+0x48), and a path
# node writes 14 bytes past its 76-byte input (mstore at +0x3a writes +0x3a..+0x5a).
# So during chainEnds: X writes 0x00..0x48, Y writes 0x80..0xc8, Z writes 0xd0..0x118.
# During pathRoot (Z is dead): X writes 0x00..0x5a (< 0x60), Y writes 0x80..0xda (< 0x120).
# LEAF is at 0x120: 32 bytes for `P || ADRS^c[0..14]`, 8 zero bytes at 0x140..0x148, then the 72 chain
# ends written in place over BODY (0x148..0x658). Each chain i reads VALUES + 18*i (BODY + 18 + 18*i)
# and writes BODY + 18*i (32 bytes up to BODY + 32 + 18*i), leaving 4 bytes before chain i+1 (and before
# SIBLINGS at BODY + 1314).
X, Y, Z = 0x00, 0x80, 0xD0
LEAF = 0x120
LEAF_ZERO = LEAF + 0x20
BODY = LEAF + 0x28
VALUES = BODY + N
SIBLINGS = VALUES + N * CHAINS
END = BODY + BODY_LENGTH

# FIPS 205 compressed address types sit at byte 27 of `P || ADRS^c` (bits 32..39 of word 0):
# chain = 0, leaf (WOTS+ pk) = 1, tree node = 2.
LEAF_TYPE = 1 << 32
TREE_TYPE = 2 << 32
# In word 1 (`+0x20`), bytes 0..4 hold BE_32(chain) and bytes 4..8 hold BE_32(position).
STEP1 = 1 << 192
STEP2 = 2 << 192

# The codeword check, which the verifier and the file of its parts both get. The masks take every second pair of
# bits and every second half of a byte. The product has the sum of the 18 bytes in byte 14 of the word (256^17).
IS_CODEWORD = f"""\
/// Whether the digest, in the low {N} bytes of `digits`, is a codeword: its {CHAINS} digits of two
/// bits sum to {TARGET_SUM}. The digits are summed in pairs, then per byte, then the bytes by a
/// product, whose byte {32 - N} has the sum of all of them. No sum depends on the byte order,
/// and none reaches the next byte: a byte sums to 12 at most, 17 bytes to 204, and all {N} to {3 * CHAINS}.
function isCodeword(digits) -> r {{
    let x :=
        add(
            and(digits, 0x{"33" * N}),
            and(shr(2, digits), 0x{"33" * N})
        )
    x := add(
        and(x, 0x{"0f" * N}),
        and(shr(4, x), 0x{"0f" * N})
    )
    r := eq(byte({32 - N}, mul(x, 0x{"01" * N})), {TARGET_SUM})
}}""".split("\n")


def word18(n):
    """An 18-byte constant, with its leading zeros."""
    assert 0 <= n < 1 << (8 * N)
    return f"0x{n:0{2 * N}x}"


def word32(n):
    """A 32-byte constant, with its leading zeros."""
    assert 0 <= n < 1 << 256
    return f"0x{n:064x}"


def at(address):
    """A memory address."""
    return "0" if address == 0 else hex(address)


def digit_bit(chain):
    """Where the low bit of a chain's digit is in the 18-byte digest, read as a big-endian number.

    Digits are unpacked MSB-first (FIPS 205 `base_2b`): chain `i` is in byte `i // 4` at bit offset
    `6 - 2 * (i % 4)` within that byte, so at bit `136 - 8 * (i // 4) + 6 - 2 * (i % 4) = 142 - 2 * i`.
    """
    return 8 * N - 2 - 2 * chain


def chain_block(i):
    low = 1 << digit_bit(i)

    def step(buffer, result):
        return [
            f"mstore8({at(buffer + 0x23)}, {i})",
            f"mstore({at(buffer + 0x28)}, v)",
            result,
        ]

    return [
        f"// Chain {i}.",
        "{",
        f"let v := mload({hex(VALUES + N * i)})",
        f"if iszero(and(threes, {word18(low)})) {{",
        f"if iszero(and(digits, {word18(2 * low)})) {{",
        f"if iszero(and(digits, {word18(low)})) {{",
        *step(Z, f"v := keccak256({at(Z)}, {hex(STEP_LENGTH)})"),
        "}",
        *step(Y, f"v := keccak256({at(Y)}, {hex(STEP_LENGTH)})"),
        "}",
        *step(X, f"v := keccak256({at(X)}, {hex(STEP_LENGTH)})"),
        "}",
        f"mstore({hex(BODY + N * i)}, v)",
        "}",
    ]


def node_second(level):
    """The second word of a tree node's prefix: `BE_32(level) || BE_32(e >> level)` in the top 8 bytes.

    `idx192` holds `e << 192` (in bytes 4..8). Shifting right by `level` (`1..31`) puts `e >> level`
    in bytes 4..8 and spills the dropped low bits into bytes 8..12, which `mstore(here + 0x28, left)`
    immediately overwrites. At level 32 `e >> 32 == 0`, so the word is `shl(224, 32)` alone.
    """
    tag = f"shl(224, {level})"
    if level == LEVELS:
        return tag
    return f"or({tag}, shr({level}, idx192))"


def right_child_bit(level):
    """The bit of `e` (uint32) that says whether the path's node below `level` is a right child."""
    return hex(1 << (level - 1))


def path_levels(at_zero):
    out = []
    for level in range(1, LEVELS + 1):
        sibling = f"mload({hex(SIBLINGS + N * (level - 1))})"
        # Odd levels are built in X and even ones in Y, so a node is hashed from one buffer into the other.
        here, there = (X, Y) if level % 2 else (Y, X)
        node = "node" if level == 1 else f"keccak256({at(there)}, {hex(NODE_LENGTH)})"
        left, right = at(here + 0x28), at(here + 0x3A)
        out.append(f"// Level {level}.")
        if at_zero:
            out += [
                f"mstore8({at(here + 0x23)}, {level})",
                f"mstore({left}, {node})",
                f"mstore({right}, {sibling})",
            ]
            continue
        out += [
            f"mstore({at(here + 0x20)}, {node_second(level)})",
            f"switch and(e, {right_child_bit(level)})",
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
    """The cases of a switch on the level, each with the second prefix word of the node and its side."""
    out = []
    for level in range(1, LEVELS + 1):
        out += [
            f"case {level} {{",
            f"second := {node_second(level)}",
            f"right := iszero(iszero(and(e, {right_child_bit(level)})))",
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
        "X_ADDR": hex(X + 0x20),
        "Y_ADDR": hex(Y + 0x20),
        "Z_ADDR": hex(Z + 0x20),
        "LEAF": hex(LEAF),
        "LEAF_ZERO": hex(LEAF_ZERO),
        "BODY": hex(BODY),
        "VALUES": hex(VALUES),
        "SIBLINGS": hex(SIBLINGS),
        "END": hex(END),
        "SAVED_LENGTH": hex(END - 0x80),
        "KEY_LENGTH": str(KEY_LENGTH),
        "MESSAGE_LENGTH": str(MESSAGE_LENGTH),
        "INDEX_LENGTH": str(INDEX_LENGTH),
        "BODY_LENGTH": str(BODY_LENGTH),
        "SIGNATURE_LENGTH": str(SIGNATURE_LENGTH),
        "DIGEST_LENGTH": hex(DIGEST_LENGTH),
        "LEAF_LENGTH": hex(LEAF_LENGTH),
        "NODE_LENGTH": hex(NODE_LENGTH),
        "LEVELS": str(LEVELS),
        "FRAME": word32(FRAME),
        "STEP1": word32(STEP1),
        "STEP2": word32(STEP2),
        "LEAF_TYPE": hex(LEAF_TYPE),
        "TREE": hex(TREE_TYPE),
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
