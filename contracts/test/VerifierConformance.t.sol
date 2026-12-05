// SPDX-License-Identifier: MIT
pragma solidity 0.8.38;

import {Test} from "forge-std/Test.sol";
import {LeanXmssReferenceHarness} from "./LeanXmss.t.sol";
import {LeanXmssVectors} from "./helpers/LeanXmssVectors.sol";

/// What every verifier of leanXMSS has to pass. The verifier under test is the one behind
/// `verifies`, and each verifier has a contract that runs these tests on it.
abstract contract VerifierConformance is Test {
    /// One of leanVM's cases, and which of the two checks of a verification it passes:
    /// `codeword`, that its digest is a codeword, and `root`, that its path reaches the root of
    /// its key. A case verifies when it passes both.
    struct LeanVmCase {
        string name;
        bool codeword;
        bool root;
    }

    /// Whether the verifier under test accepts the signature.
    function verifies(bytes32 key, bytes32 message, bytes memory signature)
        internal
        view
        virtual
        returns (bool);

    /// leanVM's 12 cases, by the names that `xmss/sync-vectors.sh` gives them: its test
    /// signature, which verifies, and the 11 changes of it, which don't. `format.md`, next to
    /// the cases, says what each one changes.
    ///
    /// The two `digit_sum` cases fail the codeword check alone, since leanVM built them so. The
    /// changes of a chain value, of a sibling and of the root keep the digest, so they fail the
    /// root alone. The other four change what the digest hashes, and a digest is a codeword
    /// about once in 140,000, so they fail both.
    function leanVmCases() internal pure returns (LeanVmCase[12] memory) {
        return [
            LeanVmCase("verify_valid", true, true),
            LeanVmCase("verify_reject_leaf_index", false, false),
            LeanVmCase("verify_reject_randomizer", false, false),
            LeanVmCase("verify_reject_first_chain_value", true, false),
            LeanVmCase("verify_reject_last_chain_value", true, false),
            LeanVmCase("verify_reject_first_path_node", true, false),
            LeanVmCase("verify_reject_last_path_node", true, false),
            LeanVmCase("verify_reject_root", true, false),
            LeanVmCase("verify_reject_public_param", false, false),
            LeanVmCase("verify_reject_message", false, false),
            LeanVmCase("verify_reject_digit_sum_132", false, true),
            LeanVmCase("verify_reject_digit_sum_134", false, true)
        ];
    }

    /// The case of leanVM with that name, which has a key and a message of 32 bytes.
    function leanVmCase(string memory name)
        internal
        view
        returns (LeanXmssVectors.VerifyCase memory c)
    {
        c = LeanXmssVectors.loadCase(string.concat(LeanXmssVectors.DIR, "verify/", name));
        assertTrue(LeanXmssVectors.representable(c), name);
    }

    /// The verifier gives the output of each of leanVM's cases, and each output is the one that
    /// the two checks of `leanVmCases` give. The directory has no other case, so a case that
    /// leanVM adds fails this test until it has a name and its checks here.
    function test_LeanVmCases() public view {
        LeanVmCase[12] memory cases = leanVmCases();
        for (uint256 i; i < cases.length; i++) {
            LeanXmssVectors.VerifyCase memory c = leanVmCase(cases[i].name);
            assertEq(c.expected, cases[i].codeword && cases[i].root, c.name);
            assertEq(
                verifies(bytes32(c.publicKey), bytes32(c.message), c.signature), c.expected, c.name
            );
        }
        assertEq(LeanXmssVectors.loadVerify().length, cases.length);
    }
}

/// Runs the tests of `VerifierConformance` on the verifier with loops, and has the tests of what
/// only that verifier gives: the root that a signature reaches.
contract VerifierWithLoopsTest is VerifierConformance {
    LeanXmssReferenceHarness internal harness;

    function setUp() public {
        harness = new LeanXmssReferenceHarness();
    }

    function verifies(bytes32 key, bytes32 message, bytes memory signature)
        internal
        view
        override
        returns (bool)
    {
        return harness.verify(key, message, signature);
    }

    /// `root` gives the two checks of each of leanVM's cases, each one whatever the other is.
    /// In the two `digit_sum` cases the digest isn't a codeword and the chain values are the
    /// key's at the digits of that digest. `root` reaches the root of the key there, so it goes
    /// on with the digits that the digest has, which is what the tests that build signatures
    /// need from it. `verify_reject_root` only changes the key, so it reaches the root of
    /// `verify_valid`.
    function test_RootGivesTheChecksOfLeanVmCases() public view {
        LeanVmCase[12] memory cases = leanVmCases();
        LeanXmssVectors.VerifyCase memory valid = leanVmCase("verify_valid");
        for (uint256 i; i < cases.length; i++) {
            LeanXmssVectors.VerifyCase memory c = leanVmCase(cases[i].name);
            (bool codeword, bytes16 reached) =
                harness.root(bytes32(c.publicKey), bytes32(c.message), c.signature);
            assertEq(codeword, cases[i].codeword, c.name);
            assertEq(reached == bytes16(bytes32(c.publicKey)), cases[i].root, c.name);
            if (LeanXmssVectors.eq(c.name, "verify_reject_root")) {
                assertEq(reached, bytes16(bytes32(valid.publicKey)), c.name);
            }
        }
    }

    /// `leafIndex` reads the four index bytes with the low one first. leanVM's test signature is
    /// at the leaf `0xa5c37e19`, as its `format.md` says, and the four bytes of that index
    /// differ. `verify_reject_leaf_index` changes the first byte.
    function test_LeafIndexOfLeanVmCases() public view {
        LeanVmCase[12] memory cases = leanVmCases();
        for (uint256 i; i < cases.length; i++) {
            LeanXmssVectors.VerifyCase memory c = leanVmCase(cases[i].name);
            bool changed = LeanXmssVectors.eq(c.name, "verify_reject_leaf_index");
            assertEq(harness.leafIndex(c.signature), changed ? 0xa5c37e18 : 0xa5c37e19, c.name);
        }
    }

    /// `verify` rejects a signature of another size, and `root` doesn't check the size: with a
    /// byte after leanVM's test signature it reaches the same root, and it reverts without the
    /// last byte. None of leanVM's cases has another size.
    function test_VerifyChecksTheSizeAndRootDoesNot() public {
        LeanXmssVectors.VerifyCase memory c = leanVmCase("verify_valid");
        bytes32 key = bytes32(c.publicKey);
        bytes32 message = bytes32(c.message);
        assertTrue(harness.verify(key, message, c.signature));

        bytes memory longer = bytes.concat(c.signature, bytes1(0));
        assertFalse(harness.verify(key, message, longer));
        (bool codeword, bytes16 reached) = harness.root(key, message, longer);
        assertTrue(codeword && reached == bytes16(key));

        bytes memory shorter = c.signature;
        assembly ("memory-safe") {
            mstore(shorter, sub(mload(shorter), 1))
        }
        assertFalse(harness.verify(key, message, shorter));
        vm.expectRevert(bytes(""));
        harness.root(key, message, shorter);
    }
}
