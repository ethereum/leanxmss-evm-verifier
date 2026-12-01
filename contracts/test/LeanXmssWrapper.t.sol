// SPDX-License-Identifier: MIT
pragma solidity 0.8.38;

import {AgainstReference} from "./LeanXmssReference.t.sol";
import {LeanXmssVectors} from "./helpers/LeanXmssVectors.sol";

/// Runs the tests of `AgainstReference` on the leanXMSS verifier of ethereum/sys-asm, which is
/// written in geas and only verifies at leaf zero. The registration contracts of sys-asm include
/// it to check a proof of possession. sys-asm has no other verifier to compare it with, and its
/// tests only replay fixed cases, so the signatures built here are the random ones it runs on.
///
/// The bytecode is the test wrapper that sys-asm assembles around the verifier, in
/// `test/vectors/sys-asm/leanxmss_test/main.hex`. `scripts/copy-wrapper.sh` copies it from a
/// checkout of sys-asm at the commit in `test/vectors/sys-asm/COMMIT`, so these tests say nothing
/// about a later commit. Its calldata is `key (32) ‖ message (32) ‖ signature (2404)`. It returns
/// the word 1 for a signature that verifies at leaf zero, and reverts with no data for anything
/// else.
contract LeanXmssWrapperTest is AgainstReference {
    address internal constant WRAPPER = address(uint160(uint256(keccak256("leanxmss_test"))));

    function setUp() public override {
        super.setUp();
        string memory code = vm.readFile("test/vectors/sys-asm/leanxmss_test/main.hex");
        vm.etch(WRAPPER, vm.parseBytes(string.concat("0x", vm.trim(code))));
        // EthLib's `valid_first_leaf`, the four of `leanxmss_pop.json` and the four built here.
        assertEq(keys.length, 9);
    }

    function verifies(bytes32 key, bytes32 message, bytes memory sig)
        internal
        view
        override
        returns (bool)
    {
        return accepts(bytes.concat(key, message, sig));
    }

    function verifiesAt(uint32 leaf) internal pure override returns (bool) {
        return leaf == 0;
    }

    /// Calls the wrapper, and returns whether it accepted the calldata. A call either returns
    /// the word 1 or reverts with no data.
    function accepts(bytes memory data) internal view returns (bool ok) {
        bytes memory out;
        (ok, out) = WRAPPER.staticcall(data);
        if (ok) assertEq(out, abi.encode(uint256(1)));
        else assertEq(out.length, 0);
    }

    /// forge-config: default.fuzz.runs = 2
    /// forge-config: deep.fuzz.runs = 250
    function testFuzz_VerifiesWhatTheReferenceDoes(uint32 leaf, uint8 shape, uint256 salt)
        public
        view
        override
    {
        super.testFuzz_VerifiesWhatTheReferenceDoes(leaf, shape, salt);
    }

    /// forge-config: default.fuzz.runs = 2
    /// forge-config: deep.fuzz.runs = 250
    function testFuzz_RejectsADigestThatIsNotACodeword(uint8 kind, uint256 salt)
        public
        view
        override
    {
        super.testFuzz_RejectsADigestThatIsNotACodeword(kind, salt);
    }

    /// The wrapper gives the output of every case at leaf zero, which `leafZeroCases` checks.
    function test_GivesTheOutputOfTheCasesAtLeafZero() public view {
        assertEq(leafZeroCases().length, 66);
    }

    /// Of EthLib's `verify` cases, the wrapper accepts the valid one at leaf zero. It rejects the
    /// other three valid ones at the leaf index, and the two with a short key or a short
    /// message at the size of the calldata.
    function test_EthLibVerifyVectors() public view {
        LeanXmssVectors.VerifyCase[] memory cases = LeanXmssVectors.loadVerify();
        uint256 accepted;
        for (uint256 i; i < cases.length; i++) {
            LeanXmssVectors.VerifyCase memory c = cases[i];
            bool expected = c.expected && leafOf(c.signature) == 0;
            assertEq(accepts(bytes.concat(c.publicKey, c.message, c.signature)), expected, c.name);
            if (expected) accepted++;
        }
        assertEq(cases.length, 40);
        assertEq(accepted, 1);
    }
}
