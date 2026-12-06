// SPDX-License-Identifier: MIT
pragma solidity 0.8.38;

import {console} from "forge-std/Test.sol";
import {LeanXmssSuites} from "./LeanXmssSuites.sol";
import {LeanXmssVectors} from "./LeanXmssVectors.sol";
import {SysAsmBytecode} from "./SysAsm.sol";

/// Runs mutants of the bytecode of sys-asm, and logs what each one does. A mutant is a build of
/// `test/sys-asm` with one change: a bit of a constant, an opcode, or a jump that is always or
/// never taken. The inputs have to show the change: a mutant is caught when it answers an input
/// otherwise than the build does.
///
/// The gas of an input doesn't count. The tests of a build have the gas of each case that
/// verifies, to the unit, but those numbers are fitted to the code, and a mistake that was there
/// from the start would have its gas in them.
///
/// `scripts/bytecode-mutants.py` writes the mutants, with a test contract that calls `replay`
/// or `replayDigests` on them, and reads the logs. So nothing of `forge test` runs this
/// contract.
abstract contract SysAsmMutantReplay is SysAsmBytecode {
    address internal constant MUTANT = address(uint160(uint256(keccak256("mutant"))));

    /// What a call does: it returns the word 1, it reverts with no data and gas left, it takes
    /// all its gas, or anything else, like a revert with data.
    uint256 internal constant ACCEPTS = 1;
    uint256 internal constant REJECTS = 2;
    uint256 internal constant HALTS = 3;
    uint256 internal constant OTHER = 4;

    /// The inputs of a replay, the ones that the build accepts first, with how many those are.
    /// `limit` is the gas that a mutant gets for an input: five times the most that the build
    /// takes for one. So a mutant that doesn't end runs out of gas, and one that does a little
    /// more work than the build doesn't.
    struct Inputs {
        bytes[] data;
        uint256 accepted;
        uint256 limit;
    }

    /// Runs mutants of a build of the verifier on the committed cases, the ones that verify
    /// first.
    ///
    /// `patches` has the mutants that change bytes in place, one after another: the offset in
    /// two bytes, the number of bytes in one, and the new bytes. `codes` has the ones that are
    /// a whole runtime, since they move what follows the change. A mutant has a number: the
    /// patches count from zero, and the codes follow.
    ///
    /// For each mutant it logs what it does on the first input that it answers otherwise than
    /// the build, its number, and the number of that input. A mutant that answers every input
    /// as the build does logs `survives`. The last line is `replayed`, the number of mutants
    /// and the number of inputs, so a test with no logs can't pass.
    function replay(string memory build, bytes memory patches, bytes[] memory codes) internal {
        run(sysAsmCode(build), casesOf(build), patches, codes);
    }

    /// Runs mutants of the wrapper of the codeword check on digests, as `replay` does on the
    /// cases. The digests are built from their digits, so they have the sums that no signature
    /// has: every sum from 0 to 192 in eight shapes, each digit at each value in a digest that
    /// sums to 133, with that digit moved by one, the four digests with equal digits, and 256
    /// drawn ones. Each one is followed by zeros, by `0xff` and by a hash, since the check
    /// takes a hash of 32 bytes and drops its second half. The last inputs are a codeword in
    /// calldata of other sizes.
    function replayDigests(bytes memory patches, bytes[] memory codes) internal {
        run(sysAsmCode(CODEWORD_BUILD), digests(), patches, codes);
    }

    function run(
        bytes memory code,
        Inputs memory inputs,
        bytes memory patches,
        bytes[] memory codes
    ) private {
        // What the build itself does with each input.
        vm.etch(MUTANT, code);
        inputs.limit = 1_000_000;
        uint256 most;
        for (uint256 i; i < inputs.data.length; i++) {
            (uint256 does, uint256 gas) = outcome(inputs, i);
            require(does == (i < inputs.accepted ? ACCEPTS : REJECTS), "the build is wrong");
            if (gas > most) most = gas;
        }
        inputs.limit = 5 * most;

        uint256 number;
        for (uint256 next; next < patches.length;) {
            uint256 offset = (uint256(uint8(patches[next])) << 8) | uint8(patches[next + 1]);
            uint256 length = uint8(patches[next + 2]);
            bytes memory kept = new bytes(length);
            for (uint256 i; i < length; i++) {
                kept[i] = code[offset + i];
                code[offset + i] = patches[next + 3 + i];
            }
            judge(number++, code, inputs);
            for (uint256 i; i < length; i++) {
                code[offset + i] = kept[i];
            }
            next += 3 + length;
        }
        for (uint256 i; i < codes.length; i++) {
            judge(number++, codes[i], inputs);
        }
        console.log("replayed", number, inputs.data.length);
    }

    /// Logs what the mutant with that runtime does on the first input that shows it.
    function judge(uint256 number, bytes memory code, Inputs memory inputs) private {
        vm.etch(MUTANT, code);
        // The memory of the calls is given back, so a test doesn't keep it for every mutant.
        uint256 free;
        assembly ("memory-safe") {
            free := mload(0x40)
        }
        uint256 shown;
        uint256 input;
        for (uint256 i; i < inputs.data.length; i++) {
            (uint256 does,) = outcome(inputs, i);
            if (does == (i < inputs.accepted ? ACCEPTS : REJECTS)) continue;
            (shown, input) = (does, i);
            break;
        }
        assembly ("memory-safe") {
            mstore(0x40, free)
        }
        if (shown == 0) {
            console.log("survives", number);
        } else {
            console.log(["", "accepts", "rejects", "halts", "other"][shown], number, input);
        }
    }

    /// What the code at `MUTANT` does with an input, and the gas that its frame takes.
    function outcome(Inputs memory inputs, uint256 i) private view returns (uint256, uint256) {
        // A call gets 63/64 of the gas that is left, at most.
        require(gasleft() > 2 * inputs.limit, "the test has no gas left for an input");
        (bool ok, bytes memory out) = MUTANT.staticcall{gas: inputs.limit}(inputs.data[i]);
        uint256 used = vm.lastFrameGas().gasTotalUsed;
        if (ok) return (out.length == 32 && uint256(bytes32(out)) == 1 ? ACCEPTS : OTHER, used);
        if (used >= inputs.limit) return (HALTS, used);
        return (out.length == 0 ? REJECTS : OTHER, used);
    }

    /// The calldata of a build for each committed case, the cases that verify first, and how
    /// many those are. A case with a key or a message of another size is calldata of another
    /// size, which a build rejects.
    function casesOf(string memory build) private view returns (Inputs memory inputs) {
        LeanXmssSuites.Case[] memory cases = LeanXmssSuites.all();
        inputs.data = new bytes[](cases.length);
        uint256 rejected = cases.length;
        for (uint256 i; i < cases.length; i++) {
            LeanXmssVectors.VerifyCase memory c =
                LeanXmssVectors.load(LeanXmssSuites.path(cases[i]));
            bytes memory input = buildInput(build, c.publicKey, c.message, c.signature);
            if (cases[i].fails == 0) inputs.data[inputs.accepted++] = input;
            else inputs.data[--rejected] = input;
        }
        require(inputs.accepted == rejected, "a case is neither");
    }

    /// The inputs that `replayDigests` gives the check, the hashes with a codeword first.
    function digests() private pure returns (Inputs memory inputs) {
        bytes16[] memory all = new bytes16[](193 * 8 + 64 * 4 * 3 + 4 + 256);
        uint256 count;
        for (uint256 sum; sum <= 192; sum++) {
            for (uint256 order; order < 4; order++) {
                uint8[64] memory filled;
                uint8[64] memory spread;
                for (uint256 k; k < sum; k++) {
                    filled[placeOf(order, k / 3)]++;
                    spread[placeOf(order, k % 64)]++;
                }
                all[count++] = digestOf(filled);
                all[count++] = digestOf(spread);
            }
        }
        for (uint256 i; i < 64; i++) {
            for (uint8 value; value < 4; value++) {
                // The other digits get what is left of 133, three at a time, from the one
                // after `i`.
                uint8[64] memory digits;
                digits[i] = value;
                uint256 left = 133 - value;
                for (uint256 k = 1; left > 0; k++) {
                    uint8 take = left >= 3 ? 3 : uint8(left);
                    digits[(i + k) % 64] = take;
                    left -= take;
                }
                all[count++] = digestOf(digits);
                digits[i] = value < 3 ? value + 1 : value - 1;
                all[count++] = digestOf(digits);
                digits[i] = value > 0 ? value - 1 : value + 1;
                all[count++] = digestOf(digits);
            }
        }
        for (uint8 value; value < 4; value++) {
            uint8[64] memory digits;
            for (uint256 i; i < 64; i++) {
                digits[i] = value;
            }
            all[count++] = digestOf(digits);
        }
        for (uint256 i; i < 256; i++) {
            all[count++] = bytes16(keccak256(abi.encode("a digest", i)));
        }
        require(count == all.length, "unexpected number of digests");

        // The sizes other than 32, from 0 to 64 bytes, and 32 plus 256.
        inputs.data = new bytes[](3 * count + 65);
        uint256 others = inputs.data.length;
        bytes16 codeword;
        for (uint256 i; i < count; i++) {
            bytes16 ones = bytes16(type(uint128).max);
            bytes16 other = bytes16(keccak256(abi.encode(all[i])));
            bytes16[3] memory halves = [bytes16(0), ones, other];
            bool sums = sumOf(all[i]) == 133;
            if (sums) codeword = all[i];
            for (uint256 h; h < 3; h++) {
                bytes memory input = bytes.concat(all[i], halves[h]);
                if (sums) inputs.data[inputs.accepted++] = input;
                else inputs.data[--others] = input;
            }
        }
        for (uint256 size; size <= 64; size++) {
            bytes memory input = bytes.concat(codeword, new bytes(16 + 256));
            uint256 length = size == 32 ? 288 : size;
            assembly ("memory-safe") {
                mstore(input, length)
            }
            inputs.data[--others] = input;
        }
        require(inputs.accepted == others && inputs.accepted > 0, "unexpected digests");
    }

    /// The digest with those 64 digits: digit `i` is bits `2i` and `2i + 1` of the digest as a
    /// little-endian number.
    function digestOf(uint8[64] memory digits) private pure returns (bytes16) {
        bytes memory digest = new bytes(16);
        for (uint256 i; i < digits.length; i++) {
            digest[i / 4] |= bytes1(digits[i] << uint8(2 * (i % 4)));
        }
        return bytes16(digest);
    }

    /// The sum of the 64 digits of a digest, one digit at a time.
    function sumOf(bytes16 digest) private pure returns (uint256 sum) {
        for (uint256 i; i < 64; i++) {
            sum += (uint8(digest[i / 4]) >> (2 * (i % 4))) & 3;
        }
    }

    /// The digit that step `k` of a walk over the 64 digits is at, in one of four orders: from
    /// the first digit, from the last one, and two that jump.
    function placeOf(uint256 order, uint256 k) private pure returns (uint256) {
        if (order == 0) return k;
        if (order == 1) return 63 - k;
        return order == 2 ? (37 * k + 11) % 64 : (5 * k) % 64;
    }
}
