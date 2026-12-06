// SPDX-License-Identifier: MIT
pragma solidity 0.8.38;

import {LeanXmss} from "../src/LeanXmss.sol";
import {LeanXmssBuilder} from "./helpers/LeanXmssBuilder.sol";
import {LeanXmssHarness, LeanXmssMemoryHarness} from "./helpers/LeanXmssHarnesses.sol";
import {LeanXmssVectors} from "./helpers/LeanXmssVectors.sol";
import {SolidityVerifierConformance} from "./VerifierConformance.sol";

/// Runs the tests of `VerifierConformance` on the unrolled verifier, `src/LeanXmss.sol`, and has
/// the tests of what only that verifier does: it works at fixed memory addresses, over the
/// memory of its caller, and it has a bound on its gas.
contract UnrolledVerifierTest is SolidityVerifierConformance {
    // --- What a verification costs ------------------------------------------------------------
    //
    // The gas is the one of the frame of `verify` behind its harness, with the ABI decoding, in
    // new memory. `scripts/gas-model.py` finds these numbers again after a change of the
    // verifier.

    /// What a signature that verifies costs at leaf 0, where the path has code of its own, and at
    /// another leaf before what its right children add. Both are with every chain at digit 2 or
    /// 3.
    uint256 internal constant GAS_AT_LEAF_ZERO = 11_419;
    uint256 internal constant GAS_AT_ANOTHER_LEAF = 13_534;
    /// What a node of the path that is a right child adds, which is a bit of the leaf index.
    uint256 internal constant GAS_OF_A_RIGHT_CHILD = 10;

    /// The most that a signature costs, which `test_GasBoundIsTheMostOfTheModel` works out from
    /// the numbers above and `chainGas`. A signature that doesn't verify costs no more: it does
    /// the same or it stops before. Every verification of these tests is checked against it.
    uint256 internal constant GAS_BOUND = 13_889;

    /// The most that `verify` adds to its gas when its caller has used memory, up to 4 kB: it
    /// copies what it writes over and puts it back. With more memory it adds more, 818 gas after
    /// 64 kB, since the copy goes past what the caller has.
    uint256 internal constant GAS_OF_KEEPING_MEMORY = 559;

    LeanXmssMemoryHarness internal memoryHarness;

    function setUp() public override {
        super.setUp();
        verifier = address(new LeanXmssHarness());
        memoryHarness = new LeanXmssMemoryHarness();
    }

    function verifies(bytes32 key, bytes32 message, bytes memory signature)
        internal
        view
        override
        returns (bool accepted)
    {
        accepted = super.verifies(key, message, signature);
        assertLe(vm.lastFrameGas().gasTotalUsed, GAS_BOUND);
    }

    /// What chain `chain` adds to the gas at a digit. It is counted against chains at digits 2
    /// and 3 that take the same steps, which add nothing. The digits of a codeword sum to 133,
    /// so every signature that verifies has the same 59 chain steps, and a step costs the same
    /// wherever it is. What differs is the tests that a chain makes to find its digit: one at 3,
    /// two at 2, and three at 1 and at 0. Three steps in one chain take one test fewer than in
    /// three chains, which is the 21 gas of a chain at digit 0. The first chain has other
    /// numbers, since the compiler lays it out in another way.
    function chainGas(uint256 chain, uint256 digit) internal pure returns (int256) {
        if (chain == 0) return [int256(-17), 6, 6, 0][digit];
        return [int256(-21), 1, 0, 0][digit];
    }

    /// What a signature that verifies costs, from its leaf and the digits of its digest.
    function modelGas(uint32 leaf, uint256[64] memory digits) internal pure returns (uint256) {
        int256 gas = int256(GAS_AT_LEAF_ZERO);
        if (leaf != 0) gas = int256(GAS_AT_ANOTHER_LEAF);
        for (uint256 level; level < 32; level++) {
            if ((leaf >> level) & 1 == 1) gas += int256(GAS_OF_A_RIGHT_CHILD);
        }
        for (uint256 chain; chain < digits.length; chain++) {
            gas += chainGas(chain, digits[chain]);
        }
        return uint256(gas);
    }

    /// The model gives the gas of each of the 233 cases that verify, to the unit. They take
    /// every chain at every digit and paths of every shape, so the model has what a verification
    /// does. With `LEANXMSS_PRINT_GAS` the test prints what `scripts/gas-model.py` reads.
    function test_GasOfAValidCaseIsWhatTheModelGives() public {
        bool print = vm.envOr("LEANXMSS_PRINT_GAS", false);
        for (uint256 i; i < validPaths.length; i++) {
            (uint256 gas, uint32 leaf, uint256[64] memory digits) = this.gasOfCase(validPaths[i]);
            if (print) emit log_string(gasLine(gas, leaf, digits));
            else assertEq(gas, modelGas(leaf, digits), validPaths[i]);
        }
    }

    /// The gas that the verifier takes on a case that verifies, with its leaf and its digits.
    /// It doesn't compare the gas with `GAS_BOUND`, as `verifies` does: after a change of the
    /// verifier that takes more, `scripts/gas-model.py` reads the new numbers from here.
    function gasOfCase(string calldata path)
        external
        view
        returns (uint256 gas, uint32 leaf, uint256[64] memory digits)
    {
        LeanXmssVectors.VerifyCase memory c = LeanXmssVectors.load(path);
        bytes32 key = bytes32(c.publicKey);
        assertTrue(super.verifies(key, bytes32(c.message), c.signature), path);
        gas = vm.lastFrameGas().gasTotalUsed;
        leaf = LeanXmssBuilder.leafOf(c.signature);
        digits = loops.digits(
            loops.messageDigest(
                LeanXmssBuilder.parameterOf(key),
                leaf,
                bytes32(c.message),
                LeanXmssBuilder.randomizerOf(c.signature)
            )
        );
    }

    /// `gas <gas> <leaf> <the 64 digits>`.
    function gasLine(uint256 gas, uint32 leaf, uint256[64] memory digits)
        internal
        pure
        returns (string memory line)
    {
        line = string.concat("gas ", vm.toString(gas), " ", vm.toString(uint256(leaf)), " ");
        for (uint256 chain; chain < digits.length; chain++) {
            line = string.concat(line, vm.toString(digits[chain]));
        }
    }

    /// `GAS_BOUND` is the most that the model gives: at a leaf whose 32 nodes are right
    /// children, for the digits that cost the most among the ones with 59 chain steps. The test
    /// tries every digit of the first chain with every number of the other 63 chains at each
    /// digit.
    function test_GasBoundIsTheMostOfTheModel() public pure {
        int256 most = type(int256).min;
        for (uint256 first; first < 4; first++) {
            // The other chains have the steps that the first one leaves.
            uint256 steps = 59 - (3 - first);
            for (uint256 zeros; 3 * zeros <= steps; zeros++) {
                for (uint256 ones; 3 * zeros + 2 * ones <= steps; ones++) {
                    uint256 twos = steps - 3 * zeros - 2 * ones;
                    if (zeros + ones + twos > 63) continue;
                    int256 gas = chainGas(0, first);
                    gas += int256(zeros) * chainGas(1, 0) + int256(ones) * chainGas(1, 1);
                    gas += int256(twos) * chainGas(1, 2);
                    if (gas > most) most = gas;
                }
            }
        }
        // Six for the first chain at digit 1 or 2, and one for each of 29 chains at digit 1.
        assertEq(most, 35);
        assertEq(GAS_AT_ANOTHER_LEAF + 32 * GAS_OF_A_RIGHT_CHILD + uint256(most), GAS_BOUND);
        assertGt(GAS_AT_ANOTHER_LEAF, GAS_AT_LEAF_ZERO);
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
    ///
    /// It then costs more than in new memory, by at most `GAS_OF_KEEPING_MEMORY`: it copies what
    /// it writes over and puts it back.
    function test_LeavesTheMemoryOfItsCallerAsItWas() public view {
        string[4] memory paths = memoryCases();
        for (uint256 p; p < paths.length; p++) {
            LeanXmssVectors.VerifyCase memory c = LeanXmssVectors.load(paths[p]);
            bytes32 key = bytes32(c.publicKey);
            bytes32 message = bytes32(c.message);
            (bool expected, uint256 inNewMemory) = memoryHarness.verify(key, message, c.signature);
            assertEq(expected, c.output == LeanXmssVectors.Output.True, paths[p]);
            // An array of `size` bytes leaves the pointer `0xa0` and `size`, rounded up to a
            // word, after the start of memory. The last size is 4 kB.
            uint256 around = LeanXmss.MEMORY_END + 0x100;
            for (uint256 size; size <= 4096; size += size < 96 ? 1 : size < around ? 32 : 1024) {
                (bool accepted, uint256 gas) =
                    memoryHarness.verifyAfterAllocating(key, message, c.signature, size);
                assertEq(accepted, expected, paths[p]);
                assertLe(gas, inNewMemory + GAS_OF_KEEPING_MEMORY, paths[p]);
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
