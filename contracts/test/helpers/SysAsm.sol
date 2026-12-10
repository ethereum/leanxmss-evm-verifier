// SPDX-License-Identifier: MIT
pragma solidity 0.8.38;

import {Test} from "forge-std/Test.sol";
import {LeanXmssBuilder} from "./LeanXmssBuilder.sol";

/// What the tests of the bytecode of ethereum/sys-asm share. The bytecode is in `test/sys-asm`,
/// where `scripts/copy-wrapper.sh` copies it from a checkout of sys-asm at the commit in
/// `test/sys-asm/COMMIT`. The tests say nothing about a later commit.
abstract contract SysAsmBytecode is Test {
    /// The three builds of the test wrapper of the verifier. The first takes
    /// `key (36) ‖ message (36) ‖ signature (1894)`. The other two have the offsets that a
    /// contract gives the verifier, and take
    ///
    ///   message (36) ‖ 12 bytes ‖ key (36) ‖ filler ‖ signature (1894)
    ///
    /// with a filler of 36 bytes for the validator contract and none for the builder contract.
    /// They read neither the 12 bytes nor the filler.
    string internal constant WRAPPER_BUILD = "leanxmss_test";
    string internal constant BUILDER_BUILD = "leanxmss_builder_test";
    string internal constant VALIDATOR_BUILD = "leanxmss_validator_test";
    /// The wrapper of the codeword check, which takes a hash of 32 bytes.
    string internal constant CODEWORD_BUILD = "leanxmss_codeword_test";

    /// Whether a build has the offsets of a contract.
    function hasOffsets(string memory build) internal pure returns (bool) {
        return !same(build, WRAPPER_BUILD);
    }

    /// The bytes that a build with offsets has between the key and the signature.
    function fillerLength(string memory build) internal pure returns (uint256) {
        if (same(build, BUILDER_BUILD)) return 0;
        require(same(build, VALIDATOR_BUILD), "not a build with offsets");
        return 36;
    }

    /// The calldata of a build for a key, a message and a signature, of any sizes. The bytes
    /// that a build with offsets doesn't read are a hash of the three fields, so they change
    /// with every call.
    function buildInput(
        string memory build,
        bytes memory key,
        bytes memory message,
        bytes memory signature
    ) internal pure returns (bytes memory) {
        if (!hasOffsets(build)) return bytes.concat(key, message, signature);
        bytes32 unread = keccak256(abi.encode(key, message, signature));
        bytes memory filler = bytes.concat(
            keccak256(abi.encode(unread)), bytes4(keccak256(abi.encode(unread, uint256(1))))
        );
        uint256 length = fillerLength(build);
        assembly ("memory-safe") {
            mstore(filler, length)
        }
        return bytes.concat(message, bytes12(unread), key, filler, signature);
    }

    /// The size of the calldata that a build takes.
    function buildInputLength(string memory build) internal pure returns (uint256) {
        return (hasOffsets(build)
                    ? 48 + LeanXmssBuilder.KEY_LENGTH + fillerLength(build)
                    : LeanXmssBuilder.KEY_LENGTH + LeanXmssBuilder.MESSAGE_LENGTH)
            + LeanXmssBuilder.SIGNATURE_LENGTH;
    }

    function same(string memory a, string memory b) private pure returns (bool) {
        return keccak256(bytes(a)) == keccak256(bytes(b));
    }

    /// The runtime code of a build of `test/sys-asm`, by the name of its directory.
    function sysAsmCode(string memory name) internal view returns (bytes memory) {
        string memory file = string.concat("test/sys-asm/", name, "/main.hex");
        return vm.parseBytes(string.concat("0x", vm.trim(vm.readFile(file))));
    }

    /// Calls a wrapper, and returns whether it accepted the calldata. A wrapper either returns
    /// the word 1 or reverts with no data, with gas left in its frame. A halt on a bad jump or
    /// on an empty stack would read as a rejection too, and it takes all the gas of its frame.
    function wrapperAccepts(address wrapper, bytes memory data) internal view returns (bool ok) {
        bytes memory out;
        (ok, out) = wrapper.staticcall(data);
        if (ok) {
            assertEq(out, abi.encode(uint256(1)));
        } else {
            assertEq(out.length, 0);
            assertGt(vm.lastFrameGas().gasRemaining, 0);
        }
    }

    /// The opcodes of `runtime`, besides the ones that push, DUP1 to DUP16 and SWAP1 to SWAP16,
    /// have to be the ones of `list`: each of them and no other. The walk skips the bytes that
    /// a push takes, which aren't opcodes.
    function checkOpcodes(bytes memory runtime, bytes memory list) internal pure {
        assertGt(runtime.length, 0);
        bool[256] memory found;
        for (uint256 i; i < runtime.length; i++) {
            uint8 opcode = uint8(runtime[i]);
            found[opcode] = true;
            // PUSH1 to PUSH32 take the bytes that follow.
            if (opcode >= 0x60 && opcode <= 0x7f) i += opcode - 0x5f;
        }
        bool[256] memory listed;
        for (uint256 i; i < list.length; i++) {
            listed[uint8(list[i])] = true;
        }
        for (uint256 opcode; opcode < 256; opcode++) {
            // PUSH0 to PUSH32, DUP1 to DUP16 and SWAP1 to SWAP16.
            if (opcode >= 0x5f && opcode <= 0x9f) continue;
            assertEq(found[opcode], listed[opcode], string.concat("opcode ", vm.toString(opcode)));
        }
    }
}
