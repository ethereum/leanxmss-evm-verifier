"""What scripts/bytecode-mutants.py and scripts/contract-mutants.py share: the mutants of a runtime,
made on its bytes, the list of the ones that survive, and the check of a run against that list.

A mutant is a runtime with one change:

  - a bit of the constant of a push changed, for every bit of every push but the ones that give
    the target of a jump, which only say where the assembler put the code,
  - an opcode replaced by another one that takes and leaves as many words: AND by OR, SHL by
    SHR, DUP2 by DUP1 and by DUP3, and so on, for each opcode of a class by each other one,
  - a JUMPI that never jumps, or that always does. The first one becomes a POP of the condition
    and JUMPDESTs, which do nothing, in the bytes of the push and of the jump. The second one
    becomes a POP, the push and a JUMP, which is one byte more, so the code after it moves and
    every target of a jump with it. A JUMPI turned into a JUMP alone would leave its condition
    on the stack, and the mutant would fail for that and not for an input.

A list of survivors is a TOML file with the hash of each runtime, the reasons, and an entry for
each instruction that has a change which survives. A run fails unless its survivors are the
listed ones, each with an end that its script knows and a reason that the list has. --update
writes the list again for the bytecode that is there: it keeps the ends of the entries that are
still survivors, and a new one gets no end, which fails until someone gives it one.
"""
import difflib
import hashlib
import json
import os
import re
import sys
import tomllib

NAMES = {
    0x00: "stop", 0x01: "add", 0x02: "mul", 0x03: "sub", 0x04: "div", 0x10: "lt", 0x11: "gt",
    0x14: "eq", 0x15: "iszero", 0x16: "and", 0x17: "or", 0x18: "xor", 0x19: "not", 0x1A: "byte",
    0x1B: "shl", 0x1C: "shr", 0x20: "keccak256", 0x33: "caller", 0x34: "callvalue",
    0x35: "calldataload", 0x36: "calldatasize", 0x37: "calldatacopy", 0x39: "codecopy",
    0x46: "chainid", 0x50: "pop", 0x51: "mload", 0x52: "mstore", 0x53: "mstore8", 0x54: "sload",
    0x55: "sstore", 0x56: "jump", 0x57: "jumpi", 0x59: "msize", 0x5B: "jumpdest", 0x5E: "mcopy",
    0x5F: "push0", 0xA0: "log0", 0xF3: "return", 0xFD: "revert",
}
CODES = {name: opcode for opcode, name in NAMES.items()}
JUMP, JUMPI, JUMPDEST, POP = CODES["jump"], CODES["jumpi"], CODES["jumpdest"], CODES["pop"]


def fail(message):
    sys.exit(f"{os.path.basename(sys.argv[0])}: {message}")


def read_code(directory, name):
    """The runtime in `<directory>/<name>/main.hex`, and the SHA-256 of the text of that file."""
    with open(os.path.join(directory, name, "main.hex")) as file:
        text = file.read().strip()
    return bytes.fromhex(text), hashlib.sha256(text.encode()).hexdigest()


def name_of(opcode):
    if 0x60 <= opcode <= 0x7F:
        return f"push{opcode - 0x5F}"
    if 0x80 <= opcode <= 0x8F:
        return f"dup{opcode - 0x7F}"
    if 0x90 <= opcode <= 0x9F:
        return f"swap{opcode - 0x8F}"
    return NAMES.get(opcode, f"0x{opcode:02x}")


def instructions(code):
    """The instructions of a runtime, each as its offset, its opcode and the bytes it pushes."""
    found, at = [], 0
    while at < len(code):
        opcode = code[at]
        size = opcode - 0x5F if 0x60 <= opcode <= 0x7F else 0
        if at + 1 + size > len(code):
            fail(f"a push at {at:#06x} goes past the end of the code")
        found.append((at, opcode, code[at + 1 : at + 1 + size]))
        at += 1 + size
    return found


def shown(instruction):
    _, opcode, pushed = instruction
    return name_of(opcode) + (f" 0x{pushed.hex()}" if pushed else "")


def jump_targets(listed):
    """The places, in a list of instructions, of the pushes that give the target of a jump: the
    ones right before a JUMP or a JUMPI. Every jump has to follow such a push, of the offset of
    a JUMPDEST, so no target is computed or kept on the stack for later. Another push can have
    the offset of a JUMPDEST as its value, like a loop bound, and it gets mutants as any
    constant does."""
    places = set()
    labels = {offset for offset, opcode, _ in listed if opcode == JUMPDEST}
    for place, (offset, opcode, _) in enumerate(listed):
        if opcode not in (JUMP, JUMPI):
            continue
        _, _, target = listed[place - 1] if place else (0, 0, b"")
        if not target or int.from_bytes(target) not in labels:
            fail(f"the jump at {offset:#06x} doesn't follow the push of a label")
        places.add(place - 1)
    return places


def always(listed, targets, place):
    """The runtime where the JUMPI at `place` always jumps: a POP of its condition, the push of
    its target and a JUMP. That is one byte more, so the targets of the jumps move."""
    # The new offset of each instruction: one more from the push of the target on.
    start = listed[place - 1][0]
    moved = {offset: offset + (offset >= start) for offset, _, _ in listed}
    out = bytearray()
    for i, (_, opcode, pushed) in enumerate(listed):
        if i == place - 1:
            out.append(POP)
        if i in targets:
            target = moved[int.from_bytes(pushed)]
            if target >= 1 << (8 * len(pushed)):
                fail(f"the target {target:#06x} of a jump no longer fits its push{len(pushed)}")
            pushed = target.to_bytes(len(pushed))
        out.append(JUMP if i == place else opcode)
        out += pushed
    return bytes(out)


def mutants_of(code, classes, changed=lambda offset: True):
    """The mutants of a runtime, each with a name, the offset of the instruction that it changes,
    and either a patch, as an offset and bytes, or a whole runtime. `classes` has the opcodes
    that take and leave as many words as each other, by name: a mutant has one of them in the
    place of another. `changed` says whether the instruction at an offset gets mutants."""
    listed = instructions(code)
    targets = jump_targets(listed)
    found = []

    def patch(offset, name, at, new):
        found.append({"name": f"{offset:04x} {name}", "at": offset, "patch": (at, bytes(new))})

    for place, (offset, opcode, pushed) in enumerate(listed):
        if not changed(offset):
            continue
        name = name_of(opcode)
        if pushed and place not in targets:
            for bit in range(8 * len(pushed)):
                at = offset + len(pushed) - bit // 8
                patch(offset, f"{name} bit {bit}", at, [code[at] ^ (1 << (bit % 8))])
        for group in classes:
            if name in group:
                for other in group:
                    if other != name:
                        patch(offset, f"{name} as {other}", offset, [CODES[other]])
        if name.startswith(("dup", "swap")):
            first = 0x80 if name.startswith("dup") else 0x90
            for other in (opcode - 1, opcode + 1):
                if first <= other <= first + 15:
                    patch(offset, f"{name} as {name_of(other)}", offset, [other])
        if opcode == JUMPI:
            # The bytes of the push and of the jump become a POP and labels, which do nothing.
            start = listed[place - 1][0]
            patch(offset, "jumpi never", start, [POP] + [JUMPDEST] * (offset - start))
            found.append(
                {"name": f"{offset:04x} jumpi always", "at": offset, "code": always(listed, targets, place)}
            )
    return found


def mutated(code, mutant):
    """The runtime of a mutant."""
    if "code" in mutant:
        return mutant["code"]
    at, new = mutant["patch"]
    return code[:at] + new + code[at + len(new) :]


def around(code, offset):
    """The instructions around the one at an offset, which is in brackets."""
    listed = instructions(code)
    place = next(i for i, instruction in enumerate(listed) if instruction[0] == offset)
    parts = []
    for i in range(max(0, place - 3), min(len(listed), place + 4)):
        parts.append(f"[{shown(listed[i])}]" if i == place else shown(listed[i]))
    return " ".join(parts)


def twin(code, mutant, other):
    """The name of the mutant of another runtime that makes the change of a mutant of `code`:
    the same change of the same instruction inside the verifier run that both runtimes share."""
    change = mutant["name"].split(" ", 1)[1]
    here, there = instructions(code), instructions(other)
    place = next(i for i, instruction in enumerate(here) if instruction[0] == mutant["at"])

    def shape(listed):
        return [0x60 if 0x5F <= opcode <= 0x7F else opcode for _, opcode, _ in listed]

    match = difflib.SequenceMatcher(None, shape(here), shape(there), autojunk=False).find_longest_match()
    if not (match.a <= place < match.a + match.size):
        fail(f"{mutant['name']}: not inside the shared run of the two runtimes")
    wanted = here[place]
    found = there[match.b + place - match.a]
    if found[1:] != wanted[1:]:
        fail(f"{mutant['name']}: the other runtime has {shown(found)} in place of {shown(wanted)}")
    return f"{found[0]:04x} {change}"


def expanded(changes, where):
    """The changes of an entry of a list, with `bits <first>-<last>` as each of those bits."""
    found = []
    for change in changes:
        match = re.fullmatch(r"(push\d+) bits (\d+)-(\d+)", change)
        if match:
            found += [f"{match[1]} bit {bit}" for bit in range(int(match[2]), int(match[3]) + 1)]
        else:
            found.append(change)
    if len(set(found)) != len(found):
        fail(f"{where}: a change is there twice")
    return found


def packed(changes):
    """The changes of an entry as a list has them: the bits of a push that are one after another
    as `bits <first>-<last>`."""
    found, bits = [], {}
    for change in changes:
        match = re.fullmatch(r"(push\d+) bit (\d+)", change)
        if match:
            bits.setdefault(match[1], []).append(int(match[2]))
        else:
            found.append(change)
    for push, numbers in bits.items():
        numbers.sort()
        first = last = numbers[0]
        for number in numbers[1:] + [None]:
            if number == last + 1:
                last = number
                continue
            found.append(f"{push} bit {first}" if first == last else f"{push} bits {first}-{last}")
            first = last = number
    return found


def read_list(path):
    """A list of survivors: the hash of each runtime, the reasons, and the end and the reason of
    each survivor, by runtime and name."""
    if not os.path.exists(path):
        return {}, {}, {}
    with open(path, "rb") as file:
        table = tomllib.load(file)
    ends = {}
    for entry in table.get("survivor", []):
        for runtime in entry["builds"]:
            for change in expanded(entry["changes"], entry["at"]):
                name = f"{entry['at']} {change}"
                if (runtime, name) in ends:
                    fail(f"{name} is in {path} twice for {runtime}")
                ends[runtime, name] = (entry.get("end", ""), entry.get("reason", ""))
    return table.get("sha256", {}), table.get("reasons", {}), ends


def quoted(text):
    return json.dumps(text, ensure_ascii=False)


def write_list(path, header, hashes, reasons, entries):
    """Writes a list of survivors, after the lines of `header`."""
    lines = header + [
        "#",
        "# An entry is an instruction of one or two runtimes, at the offset `at`, in hex. `around` has",
        "# it in brackets, between the instructions around it. `changes` has the changes of it that",
        "# survive: a bit of what it pushes, counted from the low end, with `bits 3-7` for each bit",
        "# from 3 to 7, another opcode in its place, or a jumpi that never or always jumps.",
        "",
        "# The SHA-256 of the main.hex of each runtime that the list is for.",
        "[sha256]",
    ]
    lines += [f"{runtime} = {quoted(digest)}" for runtime, digest in hashes.items()]
    lines += ["", "# Why the survivors have the end that they have.", "[reasons]"]
    for name, text in reasons.items():
        lines += [f'{name} = """', text.strip(), '"""']
    for entry in entries:
        lines += ["", "[[survivor]]"]
        lines.append(f"at = {quoted(entry['at'])}")
        lines.append(f"builds = [{', '.join(quoted(runtime) for runtime in entry['builds'])}]")
        lines.append(f"around = {quoted(entry['around'])}")
        lines.append(f"changes = [{', '.join(quoted(change) for change in packed(entry['changes']))}]")
        lines.append(f"end = {quoted(entry['end'])}")
        lines.append(f"reason = {quoted(entry['reason'])}")
    with open(path, "w") as file:
        file.write("\n".join(lines) + "\n")


def entries_of(survivors, ends, codes):
    """The entries of a list for the survivors, which are mutants by runtime and name. The
    survivors of an instruction with one end are an entry, for the runtimes that have that
    instruction at that offset between the same ones."""
    grouped = {}
    for (runtime, name), mutant in survivors.items():
        at, change = name.split(" ", 1)
        end, reason = ends.get((runtime, name), ("", ""))
        key = (at, around(codes[runtime], mutant["at"]), end, reason)
        entry = grouped.setdefault(key, {"builds": [], "changes": []})
        if runtime not in entry["builds"]:
            entry["builds"].append(runtime)
        if change not in entry["changes"]:
            entry["changes"].append(change)
    entries = [
        {"at": at, "around": text, "end": end, "reason": reason, **entry}
        for (at, text, end, reason), entry in grouped.items()
    ]
    # Every runtime of an entry has every change of it.
    for entry in entries:
        for runtime in entry["builds"]:
            for change in entry["changes"]:
                if (runtime, f"{entry['at']} {change}") not in survivors:
                    fail(f"{entry['at']} {change} survives in some of {entry['builds']} and not in {runtime}")
    return entries


def listed(path, label, hashes, update):
    """The reasons and the ends of the list of survivors at `path`. Unless `update` is about to
    write it again, the list has to be for the runtimes with those hashes."""
    listed_hashes, reasons, ends = read_list(path)
    if not update and listed_hashes != hashes:
        fail(f"{label} is for other bytecode: run the script with --update, and give each new survivor an end")
    return reasons, ends


def judged(label, survivors, codes, running, reasons, ends, allowed, update, catcher, also=None):
    """What is wrong with the survivors of a run, as lines, and their entries of the list.

    A survivor has to be in the list, with an end among `allowed` and a reason that the list
    has, and `also` can find more that is wrong with one. An entry of the list for a runtime of
    `running` has to survive still: `catcher` is what catches it otherwise. With `update` the
    list is about to be written from the run, so a survivor that it lacks and an entry that is
    caught aren't wrong."""
    wrong = []
    for (runtime, name), mutant in survivors.items():
        text = around(codes[runtime], mutant["at"])
        end, reason = ends.get((runtime, name), ("", ""))
        if (runtime, name) not in ends and not update:
            wrong.append(f"{name} survives in {runtime}, and {label} doesn't have it: {text}")
        elif end not in allowed:
            wrong.append(f"{name} in {runtime} has no end: {text}")
        elif reason not in reasons:
            wrong.append(f"{name} in {runtime}: no reason {reason!r} in {label}")
        elif also:
            wrong += also(runtime, name, mutant, end)
    entries = entries_of(survivors, ends, codes)
    for runtime, name in ends:
        if runtime in running and (runtime, name) not in survivors and not update:
            wrong.append(f"{name} is in {label} for {runtime}, and {catcher} catches it now")
    return wrong, entries


def settle(path, label, header, hashes, reasons, entries, wrong, update, summary):
    """Writes the list with `update`, prints the summary of the run, and fails if anything is
    wrong with the survivors."""
    if update:
        write_list(path, header, hashes, reasons, entries)
        print(f"wrote {label} with {len(entries)} entries")
    print(summary)
    if wrong:
        for line in wrong:
            print(line)
        fail(f"{len(wrong)} things are wrong with the survivors")
    print("The survivors are the listed ones, each with an end that holds.")
