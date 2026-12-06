// SPDX-License-Identifier: MIT
pragma solidity 0.8.38;

import {LeanXmss} from "../src/LeanXmss.sol";
import {LeanXmssBuilder} from "./helpers/LeanXmssBuilder.sol";
import {LeanXmssHarness, LeanXmssMemoryHarness} from "./helpers/LeanXmssHarnesses.sol";
import {LeanXmssVectors} from "./helpers/LeanXmssVectors.sol";
import {GasModelConformance} from "./GasModelConformance.sol";
import {SolidityVerifierConformance, VerifierConformance} from "./VerifierConformance.sol";

/// Runs the tests of `VerifierConformance` on the unrolled verifier, `src/LeanXmss.sol`, and has
/// the tests of what only that verifier does: it works at fixed memory addresses, over the
/// memory of its caller, and it has a bound on its gas.
contract UnrolledVerifierTest is SolidityVerifierConformance, GasModelConformance {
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

    /// The gasUsed of a transaction that calls `verify` with a signature that verifies: the
    /// floor of its calldata, which is more than its intrinsic gas and its execution.
    uint256 internal constant GAS_OF_A_TRANSACTION = 123_800;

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
        override(SolidityVerifierConformance, VerifierConformance)
        returns (bool accepted)
    {
        accepted = super.verifies(key, message, signature);
        assertLe(vm.lastFrameGas().gasTotalUsed, GAS_BOUND);
    }

    function acceptsForGas(LeanXmssVectors.VerifyCase memory c)
        internal
        view
        override
        returns (bool)
    {
        return super.verifies(bytes32(c.publicKey), bytes32(c.message), c.signature);
    }

    /// A chain makes tests to find its digit: one at 3, two at 2, and three at 1 and at 0.
    /// Three steps in one chain take one test fewer than in three chains, which is the 21 gas
    /// of a chain at digit 0, and a step costs the same wherever it is. The first chain has
    /// other numbers, since the compiler lays it out in another way.
    function chainGas(uint256 chain, uint256 digit) internal pure override returns (int256) {
        if (chain == 0) return [int256(-17), 6, 6, 0][digit];
        return [int256(-21), 1, 0, 0][digit];
    }

    /// Leaf 0 has code of its own for the path. At another leaf each node that is a right
    /// child, which is a bit of the index, adds the same.
    function leafGas(uint32 leaf) internal pure override returns (uint256 gas) {
        if (leaf == 0) return GAS_AT_LEAF_ZERO;
        gas = GAS_AT_ANOTHER_LEAF;
        for (uint256 level; level < 32; level++) {
            if ((leaf >> level) & 1 == 1) gas += GAS_OF_A_RIGHT_CHILD;
        }
    }

    /// `GAS_BOUND` is the most that the model gives: at a leaf whose 32 nodes are right
    /// children, for the digits that cost the most among the ones with 59 chain steps.
    function test_GasBoundIsTheMostOfTheModel() public pure {
        int256 most = mostOfTheChains();
        // Six for the first chain at digit 1 or 2, and one for each of 29 chains at digit 1.
        assertEq(most, 35);
        assertEq(GAS_AT_ANOTHER_LEAF + 32 * GAS_OF_A_RIGHT_CHILD + uint256(most), GAS_BOUND);
        assertGt(GAS_AT_ANOTHER_LEAF, GAS_AT_LEAF_ZERO);
    }

    /// The numbers of the README, for three signatures that verify: the cases of the `valid`
    /// suite at leaf 0, where a proof of possession is, and at the last leaf, and leanVM's test
    /// signature. Every node of the path is a left child at leaf 0 and a right child at the last
    /// leaf, and leanVM's leaf has both.
    ///
    /// Each one has the gas of the execution of `verify`, which the model gives too, and the
    /// gasUsed of a transaction that calls it, which has its intrinsic gas or the floor of its
    /// calldata. The floor is the larger of the two here, so the three transactions take the
    /// same. Forge only runs a call from a test as its own transaction under isolation, which
    /// is on by default since Foundry 1.9.0, and only for a CALL. `verify` is pure, so the test
    /// calls it with a low-level call.
    function test_GasOfTheReadme() public {
        vm.skip(!vm.isIsolateMode(), "measures transactions, so needs --isolate");
        string[3] memory paths = [
            "verify/valid/leaf_00000000",
            "verify/valid/leaf_ffffffff",
            "leanvm/xmss/verify/verify_valid"
        ];
        uint256[3] memory execution = [uint256(11_350), 13_696, 13_592];
        for (uint256 i; i < paths.length; i++) {
            (uint256 gas,,) = this.gasOfCase(paths[i]);
            assertEq(gas, execution[i], paths[i]);

            LeanXmssVectors.VerifyCase memory c = LeanXmssVectors.load(paths[i]);
            bytes memory data = abi.encodeCall(
                LeanXmssHarness.verify, (bytes32(c.publicKey), bytes32(c.message), c.signature)
            );
            (bool ok, bytes memory ret) = verifier.call(data);
            assertTrue(ok && abi.decode(ret, (bool)), paths[i]);
            assertEq(vm.lastFrameGas().gasTotalUsed, GAS_OF_A_TRANSACTION, paths[i]);
        }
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
