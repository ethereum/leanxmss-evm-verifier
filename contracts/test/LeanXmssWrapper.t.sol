// SPDX-License-Identifier: MIT
pragma solidity 0.8.38;

import {AgainstReference} from "./LeanXmssReference.t.sol";
import {LeanXmssVectors} from "./helpers/LeanXmssVectors.sol";

/// Runs the tests of `AgainstReference` on the leanXMSS verifier of ethereum/sys-asm, which is
/// written in geas and only verifies at the reserved leaves of a key: its first ones, as many as
/// `leanxmss_pop.json` says. The registration contracts of sys-asm include it to check a proof of
/// possession. sys-asm has no other verifier to compare it with, and its tests only replay fixed
/// cases, so the signatures built here are the random ones it runs on.
///
/// The bytecode is the test wrapper that sys-asm assembles around the verifier, in
/// `test/vectors/sys-asm/leanxmss_test/main.hex`. `scripts/copy-wrapper.sh` copies it from a
/// checkout of sys-asm at the commit in `test/vectors/sys-asm/COMMIT`, so these tests say nothing
/// about a later commit. Its calldata is `key (32) ‖ message (32) ‖ signature (2404)`. It returns
/// the word 1 for a signature that verifies at a reserved leaf, and reverts with no data for
/// anything else.
contract LeanXmssWrapperTest is AgainstReference {
    address internal constant WRAPPER = address(uint160(uint256(keccak256("leanxmss_test"))));

    string internal constant SYS_ASM = "test/vectors/sys-asm/";

    function setUp() public override {
        super.setUp();
        vm.etch(WRAPPER, code("leanxmss_test"));
        // EthLib's `valid_first_leaf`, the six at reserved leaves of `leanxmss_pop.json`, the
        // four built here and the ones at drawn reserved leaves.
        assertEq(keys.length, 11 + LeanXmssVectors.DRAWN_LEAVES);
    }

    /// The runtime code of a wrapper of `test/vectors/sys-asm`.
    function code(string memory name) internal view returns (bytes memory) {
        string memory file = string.concat(SYS_ASM, name, "/main.hex");
        return vm.parseBytes(string.concat("0x", vm.trim(vm.readFile(file))));
    }

    function verifies(bytes32 key, bytes32 message, bytes memory sig)
        internal
        view
        override
        returns (bool)
    {
        return accepts(WRAPPER, bytes.concat(key, message, sig));
    }

    function verifiesAt(uint32 leaf) internal view override returns (bool) {
        return leaf < reservedLeaves;
    }

    /// Calls a wrapper, and returns whether it accepted the calldata. A call either returns the
    /// word 1 or reverts with no data.
    function accepts(address wrapper, bytes memory data) internal view returns (bool ok) {
        bytes memory out;
        (ok, out) = wrapper.staticcall(data);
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

    /// Twelve runs in sixteen are at a reserved leaf: ten at a random one, one at the first and
    /// one at the last. The other four are at a leaf that isn't reserved, where the reference
    /// accepts the signature and the wrapper has to reject it: the first of them, a random one
    /// of the leaves that follow the reserved ones, as many as they are, a reserved leaf with
    /// one more bit set, and any leaf.
    function leafOfRun(uint32 leaf, uint8 shape) internal view override returns (uint32) {
        uint256 kind = shape % 16;
        if (kind == 0) return reservedLeaves;
        if (kind == 1) return reservedLeaves + leaf % reservedLeaves;
        if (kind == 2) {
            uint256 bits = reservedBits();
            return (leaf % reservedLeaves) | uint32(1 << (bits + (leaf >> 16) % (32 - bits)));
        }
        if (kind == 3) return leaf;
        return reservedLeaf(leaf, kind - 4);
    }

    /// One run in sixteen is at the first reserved leaf, one at the last and the others at a
    /// random one.
    function leafOfCloseRun(uint32 leaf, uint8 kind) internal view override returns (uint32) {
        return reservedLeaf(leaf, kind >> 4);
    }

    /// How many bits the index of a reserved leaf has.
    function reservedBits() internal view returns (uint256 bits) {
        while (1 << bits < reservedLeaves) bits++;
    }

    /// A reserved leaf, from a random one: the first for `pick` zero, the last for `pick` one
    /// and a random one for any other.
    function reservedLeaf(uint32 leaf, uint256 pick) internal view returns (uint32) {
        if (pick == 0) return 0;
        if (pick == 1) return reservedLeaves - 1;
        return leaf % reservedLeaves;
    }

    /// The wrapper gives the output of every fixed case, at each of the three leaves, which
    /// `fixedCases` checks.
    function test_GivesTheOutputOfTheFixedCases() public view {
        LeanXmssVectors.FixedLeaf[3] memory fixedAt = fixedLeaves();
        for (uint256 f; f < fixedAt.length; f++) {
            assertEq(fixedCases(fixedAt[f], fixedCounters(fixedAt[f])).length, 66);
        }
    }

    /// Of EthLib's `verify` cases, the wrapper accepts the valid one at leaf zero. It rejects the
    /// other three valid ones at the leaf index, since their leaves aren't reserved, and the two
    /// with a short key or a short message at the size of the calldata.
    function test_EthLibVerifyVectors() public view {
        LeanXmssVectors.VerifyCase[] memory cases = LeanXmssVectors.loadVerify();
        uint256 accepted;
        for (uint256 i; i < cases.length; i++) {
            LeanXmssVectors.VerifyCase memory c = cases[i];
            bool expected = c.expected && leafOf(c.signature) < reservedLeaves;
            bytes memory input = bytes.concat(c.publicKey, c.message, c.signature);
            assertEq(accepts(WRAPPER, input), expected, c.name);
            if (expected) {
                assertEq(leafOf(c.signature), 0, c.name);
                accepted++;
            }
        }
        assertEq(cases.length, 40);
        assertEq(accepted, 1);
    }

    /// Of the cases at the reserved leaves and past them, which leanVM signed, the wrapper
    /// accepts the ones at a reserved leaf and no other.
    function test_AcceptsTheReservedLeafCasesAtReservedLeaves() public view {
        LeanXmssVectors.VerifyCase[] memory cases =
            LeanXmssVectors.loadVerify(LeanXmssVectors.RESERVED);
        uint256 accepted;
        uint256 pastTheFirstTree;
        for (uint256 i; i < cases.length; i++) {
            LeanXmssVectors.VerifyCase memory c = cases[i];
            uint32 leaf = leafOf(c.signature);
            bytes memory input = bytes.concat(c.publicKey, c.message, c.signature);
            assertEq(accepts(WRAPPER, input), leaf < reservedLeaves, c.name);
            if (leaf < reservedLeaves) accepted++;
            if (leaf >> 16 != 0) pastTheFirstTree++;
        }
        // There are cases at reserved leaves, in the first bottom tree past them, and past that
        // tree. `LeanXmssTest` checks the leaf of each one.
        assertGt(accepted, 0);
        assertGt(cases.length, accepted + pastTheFirstTree);
        assertEq(pastTheFirstTree, 16);
    }
}
