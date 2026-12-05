// SPDX-License-Identifier: MIT
pragma solidity 0.8.38;

import {LeanXmss} from "../src/LeanXmss.sol";
import {LeanXmssHarness, LeanXmssMemoryHarness} from "./helpers/LeanXmssHarnesses.sol";
import {LeanXmssVectors} from "./helpers/LeanXmssVectors.sol";
import {SolidityVerifierConformance} from "./VerifierConformance.sol";

/// Runs the tests of `VerifierConformance` on the unrolled verifier, `src/LeanXmss.sol`, and has
/// the tests of what only that verifier does: it works at fixed memory addresses, over the
/// memory of its caller.
contract UnrolledVerifierTest is SolidityVerifierConformance {
    LeanXmssMemoryHarness internal memoryHarness;

    function setUp() public override {
        super.setUp();
        verifier = address(new LeanXmssHarness());
        memoryHarness = new LeanXmssMemoryHarness();
    }

    // --- Memory -------------------------------------------------------------------------------

    /// The cases of the memory tests: two that verify, at leaf 0 and at the last leaf, one whose
    /// digest isn't a codeword and one that only the root rejects.
    function memoryCases() internal pure returns (string[4] memory) {
        return [
            "verify/valid/leaf_00000000",
            "verify/valid/leaf_ffffffff",
            "leanvm/xmss/verify/verify_reject_message",
            "leanvm/xmss/verify/verify_reject_last_path_node"
        ];
    }

    /// `verify` gives the same answer when its caller has allocated memory, and it leaves that
    /// memory, the free memory pointer and the zero slot as they were, which the harness checks.
    /// `verify` works in the memory below `LeanXmss.MEMORY_END`, so the sizes put the free
    /// memory pointer before that address, around it and past it.
    function test_LeavesTheMemoryOfItsCallerAsItWas() public view {
        string[4] memory paths = memoryCases();
        for (uint256 p; p < paths.length; p++) {
            LeanXmssVectors.VerifyCase memory c = LeanXmssVectors.load(paths[p]);
            bytes32 key = bytes32(c.publicKey);
            bytes32 message = bytes32(c.message);
            (bool expected,) = memoryHarness.verify(key, message, c.signature);
            assertEq(expected, c.output == LeanXmssVectors.Output.True, paths[p]);
            // An array of `size` bytes leaves the pointer `0xa0` and `size`, rounded up to a
            // word, after the start of memory. The last size is 4 kB.
            uint256 around = LeanXmss.MEMORY_END + 0x100;
            for (uint256 size; size <= 4096; size += size < 96 ? 1 : size < around ? 32 : 1024) {
                (bool accepted,) =
                    memoryHarness.verifyAfterAllocating(key, message, c.signature, size);
                assertEq(accepted, expected, paths[p]);
            }
        }
    }

    /// `verify` doesn't rely on memory being zero: it gives the same answer with `0xff` in the
    /// memory that it works over.
    function test_DoesNotNeedZeroedMemory() public view {
        string[4] memory paths = memoryCases();
        for (uint256 p; p < paths.length; p++) {
            LeanXmssVectors.VerifyCase memory c = LeanXmssVectors.load(paths[p]);
            for (uint256 size; size <= 2 * LeanXmss.MEMORY_END; size += 0x1a0) {
                bool accepted = memoryHarness.verifyOverOnes(
                    bytes32(c.publicKey), bytes32(c.message), c.signature, size
                );
                assertEq(accepted, c.output == LeanXmssVectors.Output.True, paths[p]);
            }
        }
    }

    /// Two verifications in one frame give their answers, for each two of the cases in both
    /// orders. The second one runs over what the first one left in memory.
    function test_TwoVerificationsInOneFrame() public view {
        string[4] memory paths = memoryCases();
        for (uint256 i; i < paths.length; i++) {
            for (uint256 j; j < paths.length; j++) {
                LeanXmssVectors.VerifyCase memory a = LeanXmssVectors.load(paths[i]);
                LeanXmssVectors.VerifyCase memory b = LeanXmssVectors.load(paths[j]);
                bytes[2] memory signatures = [a.signature, b.signature];
                (bool first, bool second) = memoryHarness.verifyTwo(
                    [bytes32(a.publicKey), bytes32(b.publicKey)],
                    [bytes32(a.message), bytes32(b.message)],
                    signatures
                );
                assertEq(first, a.output == LeanXmssVectors.Output.True, paths[i]);
                assertEq(second, b.output == LeanXmssVectors.Output.True, paths[j]);
            }
        }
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
