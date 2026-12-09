// SPDX-License-Identifier: MIT
pragma solidity 0.8.38;

import {LeanXmssBuilder} from "./helpers/LeanXmssBuilder.sol";
import {LeanXmssVectors} from "./helpers/LeanXmssVectors.sol";
import {SolidityVerifierConformance} from "./VerifierConformance.sol";

/// Runs the tests of `VerifierConformance` on the verifier with loops, `LeanXmssReference`, and
/// has the tests of what only that verifier gives: the checks that a case fails, and each value
/// that a verification computes on its way.
///
/// A verification takes about 250k gas, so thousands fit in a test. The tests that change every
/// bit of a case, or swap every two parts of it, only run with `FOUNDRY_PROFILE=deep`, which has
/// the gas limit for them. By default this contract changes two bits of each part and swaps the
/// parts that are next to each other.
contract VerifierWithLoopsTest is SolidityVerifierConformance {
    function setUp() public override {
        super.setUp();
        verifier = address(loops);
    }

    /// `root` gives the two checks of a case, each one whatever the other is: whether its digest
    /// is a codeword, and whether its path reaches the root of its key. So the verifier fails a
    /// case for the checks that the case is built for, and not for another one. `leafIndex`
    /// reads the leaf of every case.
    function checkCase(LeanXmssVectors.Case memory listed, LeanXmssVectors.VerifyCase memory c)
        internal
        view
        override
    {
        super.checkCase(listed, c);
        if (c.signature.length >= 4) {
            assertEq(loops.leafIndex(c.signature), listed.leaf, listed.path);
        }
        // `root` doesn't check the sizes, and a case of another size fails nothing else.
        if (
            c.publicKey.length != KEY_LENGTH || c.message.length != MESSAGE_LENGTH
                || c.signature.length != SIGNATURE_LENGTH
        ) return;
        (bool codeword, bytes18 reached) = loops.root(c.publicKey, c.message, c.signature);
        assertEq(codeword, listed.fails & LeanXmssVectors.CODEWORD == 0, listed.path);
        assertEq(
            reached == LeanXmssBuilder.rootOf(c.publicKey),
            listed.fails & LeanXmssVectors.ROOT == 0,
            listed.path
        );
    }

    /// `verify` rejects a signature of another size, and `root` doesn't check the size: with a
    /// byte after leanVM's test signature it reaches the same root, and it reverts without the
    /// last byte.
    function test_VerifyChecksTheSizeAndRootDoesNot() public {
        LeanXmssVectors.VerifyCase memory c =
            LeanXmssVectors.load("leanvm/xmss/verify/verify_valid");
        assertTrue(loops.verify(c.publicKey, c.message, c.signature));

        bytes memory longer = bytes.concat(c.signature, bytes1(0));
        assertFalse(loops.verify(c.publicKey, c.message, longer));
        (bool codeword, bytes18 reached) = loops.root(c.publicKey, c.message, longer);
        assertTrue(codeword && reached == LeanXmssBuilder.rootOf(c.publicKey));

        bytes memory shorter = c.signature;
        setLength(shorter, SIGNATURE_LENGTH - 1);
        assertFalse(loops.verify(c.publicKey, c.message, shorter));
        vm.expectRevert(bytes(""));
        loops.root(c.publicKey, c.message, shorter);
    }

    // --- The traces --------------------------------------------------------------------------

    /// What a verification starts from: the parts of a case.
    struct Parts {
        bytes18 root;
        bytes18 parameter;
        bytes message;
        uint32 leaf;
        bytes18 randomizer;
        bytes values;
        bytes siblings;
    }

    /// Each trace of `vectors/trace` has the values that this verifier computes for its case:
    /// the digest, its digits, the ends of the chains, the leaf and the node of each level. The
    /// generator writes them from leanVM's functions, so this is their check by other code.
    function test_TracesHaveTheValuesOfAVerification() public view {
        string[3] memory names = ["leaf_00000000", "leaf_ffffffff", "verify_valid"];
        string memory dir = string.concat(LeanXmssVectors.VECTORS, "trace");
        assertEq(vm.readDir(dir).length, names.length);
        for (uint256 i; i < names.length; i++) {
            this.checkTrace(vm.readFile(string.concat(dir, "/", names[i], ".json")));
        }
    }

    /// Checks a trace against what the verifier computes for its case.
    function checkTrace(string calldata trace) external view {
        LeanXmssVectors.VerifyCase memory c =
            LeanXmssVectors.load(vm.parseJsonString(trace, ".case"));
        Parts memory parts = Parts({
            root: LeanXmssBuilder.rootOf(c.publicKey),
            parameter: LeanXmssBuilder.parameterOf(c.publicKey),
            message: c.message,
            leaf: loops.leafIndex(c.signature),
            randomizer: LeanXmssBuilder.randomizerOf(c.signature),
            values: slice(c.signature, LeanXmssBuilder.VALUES, LeanXmssBuilder.SIBLINGS),
            siblings: slice(c.signature, LeanXmssBuilder.SIBLINGS, SIGNATURE_LENGTH)
        });
        assertEq(vm.parseJsonUint(trace, ".leafIndex"), parts.leaf);
        assertEq(value(trace, ".parameter"), parts.parameter);
        assertEq(value(trace, ".root"), parts.root);

        uint256[72] memory digits = checkDigits(trace, parts);
        checkChainEnds(trace, parts, digits);
        checkPath(trace, parts);
        checkHashes(trace, parts, digits);
    }

    /// The digest of a trace and its digits, which sum to 147. Returns the digits.
    function checkDigits(string calldata trace, Parts memory parts)
        internal
        view
        returns (uint256[72] memory digits)
    {
        bytes18 digest = loops.messageDigest(
            parts.randomizer, parts.parameter, parts.root, parts.leaf, parts.message
        );
        assertEq(value(trace, ".digest"), digest);
        digits = loops.digits(digest);
        uint256[] memory traced = vm.parseJsonUintArray(trace, ".digits");
        assertEq(traced.length, digits.length);
        uint256 sum;
        for (uint256 i; i < digits.length; i++) {
            assertEq(traced[i], digits[i]);
            sum += digits[i];
        }
        assertEq(vm.parseJsonUint(trace, ".digitSum"), sum);
        assertEq(sum, LeanXmssBuilder.TARGET_SUM);
    }

    /// The 72 chain ends of a trace.
    function checkChainEnds(string calldata trace, Parts memory parts, uint256[72] memory digits)
        internal
        view
    {
        bytes[] memory traced = vm.parseJsonBytesArray(trace, ".chainEnds");
        assertEq(traced.length, digits.length);
        bytes memory ends;
        for (uint256 i; i < traced.length; i++) {
            ends = bytes.concat(ends, traced[i]);
        }
        assertEq(ends, loops.chainEnds(parts.parameter, parts.leaf, digits, parts.values));
    }

    /// The leaf of a trace and the node of each of its 32 levels, of which the last one is the
    /// root of the key.
    function checkPath(string calldata trace, Parts memory parts) internal view {
        (bool codeword, bytes18 node) = loops.otsLeaf(
            parts.parameter, parts.root, parts.leaf, parts.message, parts.randomizer, parts.values
        );
        assertTrue(codeword);
        assertEq(value(trace, ".leaf"), node);
        bytes[] memory nodes = vm.parseJsonBytesArray(trace, ".nodes");
        assertEq(nodes.length, 32);
        for (uint256 level; level < nodes.length; level++) {
            bytes18 sibling = bytes18(slice(parts.siblings, N * level, N * level + N));
            node = loops.parent(parts.parameter, parts.leaf, level, node, sibling);
            assertEq(bytes18(nodes[level]), node);
        }
        assertEq(node, parts.root);
    }

    /// A trace has the bytes that six of the hashes of its verification take: the digest, one
    /// step of a chain, the leaf, and the nodes of levels 1, 17 and 32. Each one hashes to the
    /// output next to it, and that output is the value that the trace has at that place. The
    /// chain step leaves a value between the one of the signature and the end of its chain,
    /// which the trace doesn't have, so the check walks the chain from it to its end.
    function checkHashes(string calldata trace, Parts memory parts, uint256[72] memory digits)
        internal
        view
    {
        string[6] memory kinds = ["digest", "chainStep", "leaf", "node", "node", "node"];
        uint8[6] memory levels = [0, 0, 0, 1, 17, 32];
        assertFalse(vm.keyExistsJson(trace, ".hashes[6]"));
        for (uint256 i; i < kinds.length; i++) {
            string memory hash = string.concat(".hashes[", vm.toString(i), "]");
            assertEq(vm.parseJsonString(trace, string.concat(hash, ".hash")), kinds[i]);
            bytes18 output = value(trace, string.concat(hash, ".output"));
            bytes memory input = vm.parseJsonBytes(trace, string.concat(hash, ".input"));
            assertEq(bytes18(keccak256(input)), output, kinds[i]);

            if (i == 0) {
                assertEq(output, value(trace, ".digest"));
            } else if (i == 1) {
                uint256 chain = vm.parseJsonUint(trace, string.concat(hash, ".chain"));
                uint256 from = vm.parseJsonUint(trace, string.concat(hash, ".from"));
                assertGe(from, digits[chain]);
                assertEq(endOfChain(parts, digits, chain, from + 1, output), chainEnd(trace, chain));
            } else if (i == 2) {
                assertEq(output, value(trace, ".leaf"));
            } else {
                assertEq(vm.parseJsonUint(trace, string.concat(hash, ".level")), levels[i]);
                string memory node = string.concat(".nodes[", vm.toString(levels[i] - 1), "]");
                assertEq(output, value(trace, node));
            }
        }
    }

    /// The end that chain `chain` reaches from `link`, its value at `position`.
    function endOfChain(
        Parts memory parts,
        uint256[72] memory digits,
        uint256 chain,
        uint256 position,
        bytes18 link
    ) internal view returns (bytes18) {
        bytes memory values = bytes.concat(parts.values);
        for (uint256 k; k < N; k++) {
            values[N * chain + k] = link[k];
        }
        uint256 digit = digits[chain];
        digits[chain] = position;
        bytes memory ends = loops.chainEnds(parts.parameter, parts.leaf, digits, values);
        digits[chain] = digit;
        return bytes18(slice(ends, N * chain, N * chain + N));
    }

    function chainEnd(string calldata trace, uint256 chain) internal pure returns (bytes18) {
        return value(trace, string.concat(".chainEnds[", vm.toString(chain), "]"));
    }

    /// A value of 18 bytes of a trace.
    function value(string calldata trace, string memory key) internal pure returns (bytes18) {
        bytes memory read = vm.parseJsonBytes(trace, key);
        assertEq(read.length, N, key);
        return bytes18(read);
    }

    /// The bytes of `data` from `from` up to `to`.
    function slice(bytes memory data, uint256 from, uint256 to)
        internal
        pure
        returns (bytes memory part)
    {
        part = new bytes(to - from);
        for (uint256 i; i < part.length; i++) {
            part[i] = data[from + i];
        }
    }

    // --- Changed bits and swapped parts ------------------------------------------------------

    function table_RejectsChangedBitsAtTheEndsOfEachPart(uint256 validCase) public view {
        assertEq(checkChangedBits(validPaths[validCase], false), 220);
    }

    function table_RejectsEveryChangedBit(uint256 base) public {
        vm.skip(!deep(), "takes 10G gas, which FOUNDRY_PROFILE=deep has");
        assertEq(checkChangedBits(validPaths[base], true), BITS);
    }

    function table_RejectsSwappedPartsNextToEachOther(uint256 validCase) public view {
        assertEq(checkSwappedParts(validPaths[validCase], false), PARTS - 1);
    }

    function table_RejectsEverySwappedPart(uint256 base) public {
        vm.skip(!deep(), "takes 4G gas, which FOUNDRY_PROFILE=deep has");
        assertEq(checkSwappedParts(validPaths[base], true), PARTS * (PARTS - 1) / 2);
    }

    // --- Signatures that a test builds -------------------------------------------------------

    /// forge-config: default.fuzz.runs = 8
    /// forge-config: deep.fuzz.runs = 500
    function testFuzz_NewSignatureFromAValidCase(uint256 which, bytes32 seed) public view {
        checkNewSignatureFromAValidCase(which, seed);
    }

    /// forge-config: default.fuzz.runs = 8
    /// forge-config: deep.fuzz.runs = 500
    function testFuzz_NewSignatureAtAnyLeaf(uint32 leaf, uint8 shape, bytes32 seed) public view {
        checkNewSignatureAtAnyLeaf(leaf, shape, seed);
    }

    /// forge-config: default.fuzz.runs = 8
    /// forge-config: deep.fuzz.runs = 500
    function testFuzz_RejectsADigestThatIsNotACodeword(
        uint32 leaf,
        uint8 shape,
        uint8 kind,
        bytes32 seed
    ) public view {
        checkDigestThatIsNotACodeword(leaf, shape, kind, seed);
    }

    /// forge-config: default.fuzz.runs = 64
    /// forge-config: deep.fuzz.runs = 2000
    function testFuzz_RejectsRandomBytes(uint8 kind, bytes32 seed) public view {
        checkRandomBytes(kind, seed);
    }
}
