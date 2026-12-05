// SPDX-License-Identifier: MIT
pragma solidity 0.8.38;

import {Test} from "forge-std/Test.sol";
import {LeanXmssHarness, LeanXmssReferenceHarness} from "./LeanXmss.t.sol";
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

    // --- A window of consecutive leaves ------------------------------------------------------

    /// The bytes of an input of a sweep: `key (32) ‖ message (32) ‖ signature (1556)`.
    uint256 internal constant SWEEP_INPUT = 1620;

    /// The verifier accepts a signature at each leaf of a window of consecutive leaves, which
    /// leanVM signed under one key. The generator in `xmss/` writes the signatures, which aren't
    /// committed, and a window takes more gas than a test has. So the test only runs when
    /// `LEANXMSS_SWEEP` has the directory of the signatures, from `contracts/`. A script signs
    /// a window and runs the test:
    ///   ./scripts/sweep.sh [--from <leaf>] [--count <n>] [--key <name>] [--part <i>/<n>]
    ///
    /// The directory has the files `0.bin`, `1.bin` and so on, with the inputs one after
    /// another. The first leaf of the window is the one of the first signature, and every
    /// signature after it has to be at the next leaf, under the same key.
    function test_Sweep() public {
        string memory dir = vm.envOr("LEANXMSS_SWEEP", string(""));
        vm.skip(bytes(dir).length == 0);
        uint256 signatures;
        uint256 first;
        bytes32 key;
        for (uint256 file; vm.exists(sweepFile(dir, file)); file++) {
            (uint256 count, uint256 firstOfFile, bytes32 keyOfFile) =
                this.runSweepFile(sweepFile(dir, file));
            if (file == 0) (first, key) = (firstOfFile, keyOfFile);
            assertEq(firstOfFile, first + signatures, "the leaves are one after another");
            assertEq(keyOfFile, key, "one key signs the window");
            signatures += count;
        }
        assertGt(signatures, 0, "no signatures");
        emit log_named_uint("first leaf", first);
        emit log_named_uint("last leaf", first + signatures - 1);
        emit log_named_uint("signatures", signatures);
    }

    function sweepFile(string memory dir, uint256 file) internal pure returns (string memory) {
        return string.concat(dir, "/", vm.toString(file), ".bin");
    }

    /// Runs the inputs of a file of a sweep. It reads the file in a call of its own, so that
    /// the test doesn't keep the memory of every file.
    function runSweepFile(string memory path)
        external
        view
        returns (uint256 count, uint256 first, bytes32 key)
    {
        return this.runSweepInputs(vm.readFileBinary(path));
    }

    /// Runs inputs that are one after another. Returns how many they are, the leaf of the first
    /// one and their key.
    function runSweepInputs(bytes calldata inputs)
        external
        view
        returns (uint256 count, uint256 first, bytes32 key)
    {
        assertGt(inputs.length, 0);
        assertEq(inputs.length % SWEEP_INPUT, 0);
        count = inputs.length / SWEEP_INPUT;
        key = bytes32(inputs[:32]);
        first = leafOf(inputs[64:68]);
        for (uint256 i; i < count; i++) {
            bytes calldata input = inputs[i * SWEEP_INPUT:(i + 1) * SWEEP_INPUT];
            assertEq(bytes32(input[:32]), key);
            assertEq(leafOf(input[64:68]), first + i);
            assertTrue(verifies(key, bytes32(input[32:64]), input[64:]));
        }
    }

    /// The leaf index that a signature starts with, which is little-endian.
    function leafOf(bytes calldata index) internal pure returns (uint256 leaf) {
        for (uint256 i; i < 4; i++) {
            leaf |= uint256(uint8(index[i])) << (8 * i);
        }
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

/// Runs the tests of `VerifierConformance` on the unrolled verifier, `src/LeanXmss.sol`.
contract UnrolledVerifierTest is VerifierConformance {
    LeanXmssHarness internal harness;

    function setUp() public {
        harness = new LeanXmssHarness();
    }

    function verifies(bytes32 key, bytes32 message, bytes memory signature)
        internal
        view
        override
        returns (bool)
    {
        return harness.verify(key, message, signature);
    }

    /// The verifier gives the output of every case that `cases.json` lists: leanVM's 12 and the
    /// ones of the nine suites of this repository. The list says which checks a case fails, and
    /// a case verifies when it fails none. A case with a key or a message of another size can't
    /// be given to `verify`, whose arguments are 32 bytes, so the test counts those, and each
    /// has to be a rejected one.
    function test_EveryCase() public view {
        string memory list = vm.readFile(LeanXmssVectors.CASES);
        uint256 cases;
        uint256 verified;
        uint256 notGiven;
        for (; vm.keyExistsJson(list, caseKey(cases, "")); cases++) {
            string memory path = vm.parseJsonString(list, caseKey(cases, ".path"));
            bool expected = vm.parseJsonStringArray(list, caseKey(cases, ".fails")).length == 0;
            (bool given, bool accepted) = this.runCase(path, expected);
            assertEq(accepted, expected, path);
            if (!given) notGiven++;
            if (accepted) verified++;
        }
        assertEq(cases, 750);
        assertEq(verified, 232);
        assertEq(notGiven, 4);
    }

    /// Runs the verifier on the case at `path`, whose output has to be `expected`. Returns
    /// whether the case can be given to `verify`, and what the verifier answers when it can. It
    /// is a call of its own, so that the test doesn't keep the memory of every case.
    function runCase(string calldata path, bool expected)
        external
        view
        returns (bool given, bool accepted)
    {
        LeanXmssVectors.VerifyCase memory c =
            LeanXmssVectors.loadCase(string.concat(LeanXmssVectors.VECTORS, path));
        assertEq(c.expected, expected, path);
        given = LeanXmssVectors.representable(c);
        if (!given) {
            assertFalse(expected, path);
            return (false, false);
        }
        accepted = verifies(bytes32(c.publicKey), bytes32(c.message), c.signature);
    }

    /// The key of the case at `index` of `cases.json`, or of a field of it. Forge reads no path
    /// with a `*` as a list of strings, so the test reads the cases one by one.
    function caseKey(uint256 index, string memory field) internal pure returns (string memory) {
        return string.concat(".cases[", vm.toString(index), "]", field);
    }
}
