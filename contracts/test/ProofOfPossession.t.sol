// SPDX-License-Identifier: MIT
pragma solidity 0.8.38;

import {Test} from "forge-std/Test.sol";
import {LeanXmssHarness, LeanXmssReferenceHarness} from "./LeanXmss.t.sol";

/// Tests that the proofs of possession of `test/vectors/leanxmss_pop.json` are what they say.
/// They come from the generator in xmss/, and the registration contracts of ethereum/sys-asm are
/// tested with them. A proof is a signature at leaf 0, by the XMSS key, of
/// `M = keccak256(POP_DOMAIN ‖ chain_id ‖ bls_pubkey ‖ xmss_pubkey)`. Those contracts accept a
/// proof only at leaf 0, and the verifier they include accepts a signature at any reserved leaf.
/// So the vectors also have `M` signed at other leaves, which a contract has to reject.
/// Every signature is checked on the unrolled verifier and on the one with loops.
contract ProofOfPossessionTest is Test {
    struct Proof {
        bytes blsPubkey;
        bytes32 xmssPubkey;
        bytes32 message;
        uint256 leafIndex;
        bytes signature;
    }

    bytes32 internal constant POP_DOMAIN =
        keccak256("leanXMSS registration proof of possession v1");

    LeanXmssHarness internal harness;
    LeanXmssReferenceHarness internal referenceHarness;
    string internal vectors;
    /// The number of reserved leaves of a key, which the vectors have.
    uint256 internal reservedLeaves;

    function setUp() public {
        harness = new LeanXmssHarness();
        referenceHarness = new LeanXmssReferenceHarness();
        vectors = vm.readFile("test/vectors/leanxmss_pop.json");
        assertEq(block.chainid, vm.parseJsonUint(vectors, ".chainId"));
        reservedLeaves = vm.parseJsonUint(vectors, ".reservedLeaves");
    }

    /// Proof `i` of the generator's three valid proofs.
    function proof(uint256 i) internal view returns (Proof memory) {
        return proofAt(string.concat(".proofs[", vm.toString(i), "]"));
    }

    function proofAt(string memory key) internal view returns (Proof memory p) {
        p.blsPubkey = vm.parseJsonBytes(vectors, string.concat(key, ".blsPubkey"));
        p.xmssPubkey = vm.parseJsonBytes32(vectors, string.concat(key, ".xmssPubkey"));
        p.message = vm.parseJsonBytes32(vectors, string.concat(key, ".message"));
        p.leafIndex = vm.parseJsonUint(vectors, string.concat(key, ".leafIndex"));
        p.signature = vm.parseJsonBytes(vectors, string.concat(key, ".signature"));
    }

    /// `M` for the keys of `p`, on the chain the tests run on.
    function popMessage(Proof memory p) internal view returns (bytes32) {
        return keccak256(abi.encodePacked(POP_DOMAIN, block.chainid, p.blsPubkey, p.xmssPubkey));
    }

    /// Whether the signature of `p` verifies for `message` under its XMSS key. The two verifiers
    /// have to agree.
    function verifies(Proof memory p, bytes32 message) internal view returns (bool ok) {
        ok = harness.verify(p.xmssPubkey, message, p.signature);
        assertEq(referenceHarness.verify(p.xmssPubkey, message, p.signature), ok);
    }

    /// The generator signs `M` at leaf 0.
    function test_ProofsSignTheMessageAtLeafZero() public view {
        assertEq(vm.parseJsonBytes32(vectors, ".popDomain"), POP_DOMAIN);
        for (uint256 i; i < 3; i++) {
            Proof memory p = proof(i);
            assertEq(p.message, popMessage(p));
            assertEq(p.leafIndex, 0);
            assertEq(harness.signatureIndex(p.signature), 0);
            assertTrue(verifies(p, p.message));
        }
    }

    /// One changed bit of a proof reaches each of the four checks that the registration
    /// contracts of sys-asm make on it, in the order they make them: the leaf index, the bottom
    /// layer's codeword, the top layer's codeword and the root. They have a test with one
    /// request for each check, which changes bit 0 of these bytes of the signature. `roots`
    /// shows what each change does:
    /// - Byte 3, of the leaf index. The signature is no longer at leaf 0, where a proof has to
    ///   be, and its leaf isn't a reserved one either.
    /// - Byte 4, of the bottom randomizer. The bottom layer's digest isn't a codeword.
    /// - Byte 20, of the first bottom chain value. The bottom digest is the same codeword and
    ///   the bottom tree has another root, so the top layer's digest isn't a codeword.
    /// - Byte 2148, of the first top sibling. Both digests are codewords and the root isn't the
    ///   key's.
    /// A changed digest is a codeword about once in a million, so bytes 4 and 20 are checked on
    /// these proofs and say nothing about other ones.
    function test_ChangedBitReachesEachCheck() public view {
        for (uint256 i; i < 3; i++) {
            Proof memory p = proof(i);
            (bool bottomValid, bytes16 bottom, bool topValid, bytes16 top) = roots(p);
            assertTrue(bottomValid && topValid && top == bytes16(p.xmssPubkey));
            bytes16 signed = bottom;

            p.signature[3] ^= 0x01;
            assertGe(harness.signatureIndex(p.signature), reservedLeaves);
            assertFalse(harness.verify(p.xmssPubkey, p.message, p.signature));
            p.signature[3] ^= 0x01;

            p.signature[4] ^= 0x01;
            (bottomValid,,,) = roots(p);
            assertFalse(bottomValid);
            p.signature[4] ^= 0x01;

            p.signature[20] ^= 0x01;
            (bottomValid, bottom, topValid,) = roots(p);
            assertTrue(bottomValid && bottom != signed);
            assertFalse(topValid);
            p.signature[20] ^= 0x01;

            p.signature[2148] ^= 0x01;
            (bottomValid, bottom, topValid, top) = roots(p);
            assertTrue(bottomValid && bottom == signed && topValid);
            assertTrue(top != bytes16(p.xmssPubkey));
        }
    }

    /// What the verifier with loops computes for each layer of `p`, without stopping at a digest
    /// that isn't a codeword.
    function roots(Proof memory p) internal view returns (bool, bytes16, bool, bytes16) {
        return referenceHarness.roots(p.xmssPubkey, p.message, p.signature);
    }

    /// `noDomain` is a valid signature at leaf 0 of the message without the domain. It isn't a
    /// proof of possession, since it doesn't verify for `M`.
    function test_NoDomainSignsTheMessageWithoutTheDomain() public view {
        Proof memory p = proofAt(".noDomain");
        assertEq(p.message, keccak256(abi.encodePacked(block.chainid, p.blsPubkey, p.xmssPubkey)));
        assertEq(p.leafIndex, 0);
        assertEq(harness.signatureIndex(p.signature), 0);
        assertTrue(verifies(p, p.message));
        assertFalse(verifies(p, popMessage(p)));
    }

    /// `leafOne`, `lastReservedLeaf` and `notReservedLeaf` are valid signatures of the `M` of the
    /// first proof, by its key, at three other leaves: the second reserved leaf, the last one,
    /// and the first leaf that isn't reserved. The registration contracts of sys-asm must reject
    /// the three, since none is at leaf 0. Their verifier accepts the first two, so it is a
    /// contract's own check of the leaf that rejects those.
    function test_OtherLeavesSignTheMessageOfTheFirstProof() public view {
        string[3] memory names = [".leafOne", ".lastReservedLeaf", ".notReservedLeaf"];
        uint256[3] memory leaves = [1, reservedLeaves - 1, reservedLeaves];
        for (uint256 i; i < names.length; i++) {
            assertSignsTheFirstMessageAt(names[i], leaves[i]);
        }
    }

    /// `leafPowersOfTwo` has a valid signature of the `M` of the first proof, by its key, at
    /// every reserved leaf whose index has one bit set: leaf `2^k` at position `k`. The verifier
    /// of sys-asm accepts each one, so a contract whose check of the leaf left out bit `k` of
    /// the index would accept the one at position `k`. `leafOne` and `lastReservedLeaf` aren't
    /// enough for that: a check that only reads the first byte of the index rejects both.
    function test_LeafPowersOfTwoSignTheMessageOfTheFirstProof() public view {
        uint256 k;
        for (; vm.keyExistsJson(vectors, leafPowerOfTwo(k)); k++) {
            assertSignsTheFirstMessageAt(leafPowerOfTwo(k), 1 << k);
        }
        // One for each bit of the index of a reserved leaf.
        assertEq(1 << k, reservedLeaves);
    }

    function leafPowerOfTwo(uint256 k) internal pure returns (string memory) {
        return string.concat(".leafPowersOfTwo[", vm.toString(k), "]");
    }

    /// The vector at `key` is a valid signature of the `M` of the first proof, by its key, at
    /// `leaf`.
    function assertSignsTheFirstMessageAt(string memory key, uint256 leaf) internal view {
        Proof memory first = proof(0);
        Proof memory p = proofAt(key);
        assertEq(p.blsPubkey, first.blsPubkey);
        assertEq(p.xmssPubkey, first.xmssPubkey);
        assertEq(p.message, popMessage(p));
        assertEq(p.leafIndex, leaf);
        assertEq(harness.signatureIndex(p.signature), leaf);
        assertTrue(verifies(p, p.message));
    }
}
