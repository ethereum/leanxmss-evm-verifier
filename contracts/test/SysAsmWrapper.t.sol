// SPDX-License-Identifier: MIT
pragma solidity 0.8.38;

import {LeanXmssVectors} from "./helpers/LeanXmssVectors.sol";
import {VerifierConformance} from "./VerifierConformance.sol";

/// Runs the tests of `VerifierConformance` on the leanXMSS verifier of ethereum/sys-asm, which is
/// written in geas. The registration contracts of sys-asm include it to check a proof of
/// possession, and sys-asm has no other verifier to compare it with.
///
/// The bytecode is the test wrapper that sys-asm assembles around the verifier, in
/// `test/sys-asm/leanxmss_test/main.hex`. `scripts/copy-wrapper.sh` copies it from a checkout of
/// sys-asm at the commit in `test/sys-asm/COMMIT`, so these tests say nothing about a later
/// commit. Its calldata is `key (32) ‖ message (32) ‖ signature (1556)`. It returns the word 1
/// for a signature that verifies, and reverts with no data for anything else.
///
/// The tests are skipped while `test/sys-asm/PENDING` exists: the committed wrapper is still the
/// one of the two-layer scheme, until sys-asm has the verifier for one tree.
contract SysAsmWrapperTest is VerifierConformance {
    address internal constant WRAPPER = address(uint160(uint256(keccak256("leanxmss_test"))));
    string internal constant SYS_ASM = "test/sys-asm/";
    /// The bytes that the wrapper takes.
    uint256 internal constant INPUT_LENGTH = 64 + SIGNATURE_LENGTH;

    function setUp() public virtual override {
        vm.skip(
            vm.exists(string.concat(SYS_ASM, "PENDING")), "the wrapper is for the two-layer scheme"
        );
        super.setUp();
        vm.etch(WRAPPER, code("leanxmss_test"));
    }

    /// The runtime code of a wrapper of `test/sys-asm`.
    function code(string memory name) internal view returns (bytes memory) {
        string memory file = string.concat(SYS_ASM, name, "/main.hex");
        return vm.parseBytes(string.concat("0x", vm.trim(vm.readFile(file))));
    }

    /// The calldata of the wrapper is a new copy of the three fields. A test that changes every
    /// bit of a case verifies 12,960 times, and the copies would be 21 MB of memory, which costs
    /// more than the test has. So the memory of each call is given back after it.
    function verifies(bytes32 key, bytes32 message, bytes memory signature)
        internal
        view
        override
        returns (bool accepted)
    {
        uint256 free;
        assembly ("memory-safe") {
            free := mload(0x40)
        }
        accepted = accepts(bytes.concat(key, message, signature));
        assembly ("memory-safe") {
            mstore(0x40, free)
        }
    }

    /// The wrapper takes the key, the message and the signature in a row, so it can be given a
    /// key or a message of another size, and it has to reject them.
    function checkOtherSizes(bytes memory key, bytes memory message, bytes memory signature)
        internal
        view
        override
    {
        assertFalse(accepts(bytes.concat(key, message, signature)));
    }

    /// Calls the wrapper, and returns whether it accepted the calldata. A call either returns
    /// the word 1 or reverts with no data, with gas left in its frame. A halt on a bad jump or
    /// on an empty stack would read as a rejection too, and it takes all the gas of its frame.
    function accepts(bytes memory data) internal view returns (bool ok) {
        bytes memory out;
        (ok, out) = WRAPPER.staticcall(data);
        if (ok) {
            assertEq(out, abi.encode(uint256(1)));
        } else {
            assertEq(out.length, 0);
            assertGt(vm.lastFrameGas().gasRemaining, 0);
        }
    }

    /// The wrapper rejects calldata of any size from 0 to 1700 bytes but the right one, and
    /// calldata with 256 bytes more and with 65,536 more. The calldata is the valid case whose
    /// last sibling is zeros, followed by zeros, so a wrapper that doesn't look at the size
    /// accepts it without its last bytes. `test_RejectsEveryOtherSize` has the sizes from 64
    /// bytes on, and this one also has the ones below, where the key and the message are short.
    function test_RejectsCalldataOfEveryOtherSize() public view {
        LeanXmssVectors.VerifyCase memory c =
            LeanXmssVectors.load("verify/valid/last_sibling_zeros");
        bytes memory data = bytes.concat(c.publicKey, c.message, c.signature, new bytes(65536));
        for (uint256 size; size <= 1700; size++) {
            setLength(data, size);
            if (accepts(data) != (size == INPUT_LENGTH)) {
                revert(string.concat("calldata of ", vm.toString(size), " bytes"));
            }
        }
        setLength(data, INPUT_LENGTH + 256);
        assertFalse(accepts(data));
        setLength(data, INPUT_LENGTH + 65536);
        assertFalse(accepts(data));
    }

    /// The code of the wrapper only has the opcodes that a verification needs: arithmetic,
    /// comparisons and bit operations, the hash, reads of the calldata, memory, jumps, the stack,
    /// and a return or a revert. It has no storage, no call, no log and nothing that reads the
    /// state of the chain. The walk skips the bytes that a push takes, which aren't opcodes.
    function test_TheWrapperOnlyHasTheOpcodesOfAVerification() public view {
        bytes memory runtime = WRAPPER.code;
        assertGt(runtime.length, 0);
        for (uint256 i; i < runtime.length; i++) {
            uint8 opcode = uint8(runtime[i]);
            assertTrue(allowed(opcode), string.concat("opcode ", vm.toString(uint256(opcode))));
            // PUSH1 to PUSH32 take the bytes that follow.
            if (opcode >= 0x60 && opcode <= 0x7f) i += opcode - 0x5f;
        }
    }

    function allowed(uint8 opcode) internal pure returns (bool) {
        // PUSH0 to PUSH32, DUP1 to DUP16 and SWAP1 to SWAP16.
        if (opcode >= 0x5f && opcode <= 0x9f) return true;
        // ADD, MUL, SUB, LT, GT, EQ, ISZERO, AND, OR, XOR, NOT, BYTE, SHL, SHR, KECCAK256,
        // CALLDATALOAD, CALLDATASIZE, CALLDATACOPY, POP, MLOAD, MSTORE, MSTORE8, JUMP, JUMPI,
        // JUMPDEST, MCOPY, RETURN and REVERT.
        bytes memory others = hex"0102031011141516171819" hex"1a1b1c20353637"
            hex"5051525356575b5ef3fd";
        for (uint256 i; i < others.length; i++) {
            if (uint8(others[i]) == opcode) return true;
        }
        return false;
    }

    // --- Changed bits and swapped parts ------------------------------------------------------

    function table_RejectsEveryChangedBit(uint256 validCase) public view {
        assertEq(checkChangedBits(validPaths[validCase], true), BITS);
    }

    function table_RejectsEverySwappedPart(uint256 validCase) public view {
        assertEq(checkSwappedParts(validPaths[validCase], true), PARTS * (PARTS - 1) / 2);
    }

    // --- Signatures that a test builds -------------------------------------------------------

    /// forge-config: default.fuzz.runs = 256
    /// forge-config: deep.fuzz.runs = 10000
    function testFuzz_NewSignatureFromAValidCase(uint256 which, bytes32 seed) public view {
        checkNewSignatureFromAValidCase(which, seed);
    }

    /// forge-config: default.fuzz.runs = 16
    /// forge-config: deep.fuzz.runs = 1000
    function testFuzz_NewSignatureAtAnyLeaf(uint32 leaf, uint8 shape, bytes32 seed) public view {
        checkNewSignatureAtAnyLeaf(leaf, shape, seed);
    }

    /// forge-config: default.fuzz.runs = 16
    /// forge-config: deep.fuzz.runs = 1000
    function testFuzz_RejectsADigestThatIsNotACodeword(
        uint32 leaf,
        uint8 shape,
        uint8 kind,
        bytes32 seed
    ) public view {
        checkDigestThatIsNotACodeword(leaf, shape, kind, seed);
    }

    /// forge-config: default.fuzz.runs = 256
    /// forge-config: deep.fuzz.runs = 10000
    function testFuzz_RejectsRandomBytes(uint8 kind, bytes32 seed) public view {
        checkRandomBytes(kind, seed);
    }
}
