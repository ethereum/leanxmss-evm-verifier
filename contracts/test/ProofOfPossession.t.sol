// SPDX-License-Identifier: MIT
pragma solidity 0.8.38;

import {Test} from "forge-std/Test.sol";
import {LeanXmssBuilder} from "./helpers/LeanXmssBuilder.sol";
import {LeanXmssHarness, LeanXmssReferenceHarness} from "./helpers/LeanXmssHarnesses.sol";
import {LeanXmssVectors} from "./helpers/LeanXmssVectors.sol";

/// Tests that the requests of `vectors/leanxmss_pop.json` are what the file says. They come from
/// the generator in `xmss/`, and the registration contracts of ethereum/sys-asm are tested with
/// them. A proof of possession is a signature at leaf 0, by the XMSS key, of
/// `M = keccak256(POP_DOMAIN ‖ chain_id ‖ bls_pubkey ‖ xmss_pubkey) ‖ 0x00000000` (36 bytes). A
/// contract accepts a request when its signature verifies for `M` and is at leaf 0.
///
/// The file has the requests that a contract must accept and many that it must reject, each one
/// built for one mistake of a contract. Whether a signature verifies doesn't say that an entry
/// is the one that its name says: junk doesn't verify either. So these tests compute each entry
/// again from its bytes. Every signature is checked on the unrolled verifier and on the one with
/// loops.
contract ProofOfPossessionTest is Test {
    /// A request, with what the file says about it: whether its signature verifies for the
    /// message next to it, and whether a contract must accept it on the chain of the file.
    struct Entry {
        bytes blsPubkey;
        bytes xmssPubkey;
        bytes pqData;
        bytes message;
        uint256 leafIndex;
        bytes signature;
        bool verifies;
        bool registers;
    }

    string internal constant POP_DOMAIN_NAME = "leanXMSS registration proof of possession v1";
    bytes32 internal constant POP_DOMAIN = keccak256(bytes(POP_DOMAIN_NAME));
    uint256 internal constant KEY_LENGTH = LeanXmssBuilder.KEY_LENGTH;
    uint256 internal constant MESSAGE_LENGTH = LeanXmssBuilder.MESSAGE_LENGTH;
    uint256 internal constant SIGNATURE_LENGTH = LeanXmssBuilder.SIGNATURE_LENGTH;
    uint256 internal constant N = LeanXmssBuilder.N;

    LeanXmssHarness internal harness;
    LeanXmssReferenceHarness internal loops;

    function setUp() public {
        harness = new LeanXmssHarness();
        loops = new LeanXmssReferenceHarness();
    }

    // --- The file ------------------------------------------------------------------------------

    /// The lists of the file and how many entries each one has. `zeroLastSibling` is one entry.
    function lists() internal pure returns (string[7] memory names, uint8[7] memory sizes) {
        names = [
            "proofs",
            "leafPowersOfTwo",
            "leafSeveralBits",
            "wrongMessage",
            "notCodeword",
            "wrongRoot",
            "otherChain"
        ];
        sizes = [3, 32, 3, 18, 2, 3, 2];
    }

    /// The file, which is for the chain that the tests run on. A test reads it once and keeps it
    /// in memory, since each read of a string in storage is a new copy of it.
    function file() internal view returns (string memory pop) {
        pop = vm.readFile(LeanXmssVectors.POP);
        assertEq(vm.parseJsonUint(pop, ".chainId"), block.chainid);
        assertEq(vm.parseJsonBytes32(pop, ".popDomain"), POP_DOMAIN);
    }

    /// The key of entry `i` of a list.
    function item(string memory list, uint256 i) internal pure returns (string memory) {
        return string.concat(".", list, "[", vm.toString(i), "]");
    }

    function entry(string memory pop, string memory key) internal pure returns (Entry memory e) {
        e.blsPubkey = vm.parseJsonBytes(pop, string.concat(key, ".blsPubkey"));
        e.xmssPubkey = vm.parseJsonBytes(pop, string.concat(key, ".xmssPubkey"));
        e.pqData = vm.parseJsonBytes(pop, string.concat(key, ".pqData"));
        e.message = vm.parseJsonBytes(pop, string.concat(key, ".message"));
        e.leafIndex = vm.parseJsonUint(pop, string.concat(key, ".leafIndex"));
        e.signature = vm.parseJsonBytes(pop, string.concat(key, ".signature"));
        e.verifies = vm.parseJsonBool(pop, string.concat(key, ".verifies"));
        e.registers = vm.parseJsonBool(pop, string.concat(key, ".registers"));
    }

    /// The names of the entries of a list, which have one.
    function name(string memory pop, string memory list, uint256 i)
        internal
        pure
        returns (string memory)
    {
        return vm.parseJsonString(pop, string.concat(item(list, i), ".name"));
    }

    /// `M` for the keys of a request, on the chain with that ID (36 bytes, right-padded with 4
    /// zero bytes).
    function popMessage(Entry memory e, uint256 chainId) internal pure returns (bytes memory) {
        return bytes.concat(
            keccak256(abi.encodePacked(POP_DOMAIN, chainId, e.blsPubkey, e.xmssPubkey)), bytes4(0)
        );
    }

    /// `M` for the keys of a request, on the chain of the file.
    function popMessage(Entry memory e) internal view returns (bytes memory) {
        return popMessage(e, block.chainid);
    }

    /// Whether the signature of a request verifies for `message` under its XMSS key. The two
    /// verifiers have to agree.
    function verifies(Entry memory e, bytes memory message) internal view returns (bool ok) {
        ok = harness.verify(e.xmssPubkey, message, e.signature);
        assertEq(loops.verify(e.xmssPubkey, message, e.signature), ok);
    }

    /// The two checks of the signature of a request, for the message next to it: whether its
    /// digest is a codeword, with the sum of its digits, and the root that it reaches.
    function checks(Entry memory e)
        internal
        view
        returns (bool codeword, uint256 sum, bytes18 reached)
    {
        (codeword, reached) = loops.root(e.xmssPubkey, e.message, e.signature);
        uint256[72] memory digits = loops.digits(
            loops.messageDigest(
                LeanXmssBuilder.randomizerOf(e.signature),
                LeanXmssBuilder.parameterOf(e.xmssPubkey),
                LeanXmssBuilder.rootOf(e.xmssPubkey),
                uint32(e.leafIndex),
                e.message
            )
        );
        for (uint256 i; i < digits.length; i++) {
            sum += digits[i];
        }
    }

    /// Checks what holds for every entry. Its `leafIndex` is the one of its signature. Its
    /// `verifies` is what the two verifiers answer for the message next to it. And its
    /// `registers` is that the signature verifies, that this message is `M` on the chain of the
    /// file, and that the leaf is 0.
    function checkEntry(string memory pop, string memory key) internal view {
        Entry memory e = entry(pop, key);
        assertEq(e.blsPubkey.length, 48, key);
        assertEq(e.xmssPubkey.length, KEY_LENGTH, key);
        assertEq(e.pqData.length, 32, key);
        assertEq(e.message.length, MESSAGE_LENGTH, key);
        assertEq(e.signature.length, SIGNATURE_LENGTH, key);
        assertEq(LeanXmssBuilder.leafOf(e.signature), e.leafIndex, key);
        assertEq(verifies(e, e.message), e.verifies, key);
        bool proof =
            e.verifies && keccak256(e.message) == keccak256(popMessage(e)) && e.leafIndex == 0;
        assertEq(e.registers, proof, key);
    }

    /// The file has the lists of `lists`, each with its entries and no more, `zeroLastSibling`,
    /// and nothing left out. Every entry is consistent, as `checkEntry` has it.
    function test_EveryEntryIsConsistent() public view {
        string memory pop = file();
        (string[7] memory names, uint8[7] memory sizes) = lists();
        uint256 signatures;
        for (uint256 l; l < names.length; l++) {
            assertFalse(vm.keyExistsJson(pop, item(names[l], sizes[l])), names[l]);
            for (uint256 i; i < sizes[l]; i++) {
                checkEntry(pop, item(names[l], i));
                signatures++;
            }
        }
        checkEntry(pop, ".zeroLastSibling");
        assertEq(signatures + 1, 64);
        assertEq(vm.parseJsonStringArray(pop, ".leftOut").length, 0);
        // The keys of the file: the chain, the domain, the lists, `zeroLastSibling` and `leftOut`.
        assertEq(vm.parseJsonKeys(pop, "$").length, 2 + names.length + 1 + 1);
    }

    // --- The requests that register ------------------------------------------------------------

    /// The three proofs sign `M` at leaf 0 and register. The first one has the high bit of the
    /// first byte of its randomizer set. That byte is right after the index, so a contract that
    /// reads one bit too many as the index rejects this proof.
    function test_ProofsSignTheMessageAtLeafZero() public view {
        string memory pop = file();
        for (uint256 i; i < 3; i++) {
            Entry memory e = entry(pop, item("proofs", i));
            assertEq(e.message, popMessage(e));
            assertEq(e.leafIndex, 0);
            assertEq(e.signature.length, SIGNATURE_LENGTH);
            assertEq(harness.signatureIndex(e.signature), 0);
            assertTrue(verifies(e, e.message));
            assertTrue(e.registers);
            if (i == 0) assertEq(e.signature[LeanXmssBuilder.RANDOMIZER] & 0x80, bytes1(0x80));
        }
    }

    /// `zeroLastSibling` is a proof that registers, and its last sibling is zeros. A contract
    /// that doesn't check the size reads zeros past the end of the calldata, so it accepts this
    /// request without its last bytes, which the verifiers reject.
    function test_ZeroLastSiblingRegistersAndEndsWithZeros() public view {
        string memory pop = file();
        Entry memory e = entry(pop, ".zeroLastSibling");
        assertEq(e.message, popMessage(e));
        assertTrue(e.registers && e.leafIndex == 0);
        assertTrue(verifies(e, e.message));
        bytes memory signature = e.signature;
        for (uint256 i = SIGNATURE_LENGTH - N; i < SIGNATURE_LENGTH; i++) {
            assertEq(signature[i], 0);
        }
        // The sibling before it isn't zeros, so the last one is all that a short request lacks.
        assertTrue(signature[SIGNATURE_LENGTH - N - 1] != 0);
        uint8[2] memory missing = [1, 18];
        for (uint256 i; i < missing.length; i++) {
            uint256 size = SIGNATURE_LENGTH - missing[i];
            assembly ("memory-safe") {
                mstore(signature, size)
            }
            assertFalse(verifies(e, e.message));
        }
    }

    /// One changed bit of a proof reaches each of the three checks that a registration contract
    /// makes on it, in the order that it makes them: the leaf index, the codeword and the root.
    /// The tests of sys-asm send one request for each, which changes bit 0 of these bytes of the
    /// signature:
    /// - Byte 3, of the leaf index. The signature is no longer at leaf 0.
    /// - Byte 4, of the randomizer. The digest isn't a codeword.
    /// - Byte 22, of the first chain value, and byte 1318, of the first sibling. The digest is
    ///   the same codeword and the path reaches another root.
    /// A changed digest is a codeword about once in 130,000, so byte 4 is checked on these
    /// proofs and says nothing about other ones.
    function test_ChangedBitReachesEachCheck() public view {
        string memory pop = file();
        for (uint256 i; i < 3; i++) {
            Entry memory e = entry(pop, item("proofs", i));
            bytes18 root = LeanXmssBuilder.rootOf(e.xmssPubkey);
            (bool codeword,, bytes18 reached) = checks(e);
            assertTrue(codeword && reached == root);

            e.signature[3] ^= 0x01;
            assertEq(harness.signatureIndex(e.signature), 1 << 24);
            assertFalse(verifies(e, e.message));
            e.signature[3] ^= 0x01;

            e.signature[LeanXmssBuilder.RANDOMIZER] ^= 0x01;
            (codeword,,) = checks(e);
            assertFalse(codeword);
            assertFalse(verifies(e, e.message));
            e.signature[LeanXmssBuilder.RANDOMIZER] ^= 0x01;

            uint256[2] memory offsets = [LeanXmssBuilder.VALUES, LeanXmssBuilder.SIBLINGS];
            for (uint256 k; k < offsets.length; k++) {
                e.signature[offsets[k]] ^= 0x01;
                (codeword,, reached) = checks(e);
                assertTrue(codeword && reached != root);
                assertFalse(verifies(e, e.message));
                e.signature[offsets[k]] ^= 0x01;
            }
            assertTrue(verifies(e, e.message));
        }
    }

    // --- The requests at another leaf ----------------------------------------------------------

    /// `leafPowersOfTwo` has a request at each leaf `2^k`, at position `k`, and
    /// `leafSeveralBits` at three leaves with more bits: all of them, one in each half and one in
    /// each byte. Each request has a key of its own and is right in everything but its leaf: its
    /// signature verifies for the `M` of its keys. So a contract's check of leaf 0 is all that
    /// rejects it, and each bit of that check has a request. A check that folds the bytes of
    /// the index together rejects every single bit and accepts the others.
    function test_OtherLeavesVerifyForTheMessageOfTheirKey() public view {
        string memory pop = file();
        bytes32[35] memory keyHashes;
        uint32[3] memory several = [0xffffffff, 0x00010001, 0x01010101];
        for (uint256 i; i < keyHashes.length; i++) {
            Entry memory e =
                entry(pop, i < 32 ? item("leafPowersOfTwo", i) : item("leafSeveralBits", i - 32));
            assertEq(e.leafIndex, i < 32 ? 1 << i : several[i - 32]);
            assertEq(harness.signatureIndex(e.signature), e.leafIndex);
            assertEq(e.message, popMessage(e));
            assertTrue(verifies(e, e.message));
            assertFalse(e.registers);
            keyHashes[i] = keccak256(e.xmssPubkey);
            for (uint256 j; j < i; j++) {
                assertTrue(keyHashes[i] != keyHashes[j]);
            }
        }
    }

    // --- The requests for another message ------------------------------------------------------

    /// What a wrong computation of `M` gives for a request, by the name that its entry has.
    function wrongMessage(string memory computation, Entry memory e)
        internal
        view
        returns (bytes memory)
    {
        bytes32 chain = bytes32(block.chainid);
        bytes memory bls = e.blsPubkey;
        bytes memory xmss = e.xmssPubkey;
        if (eq(computation, "leftPaddedMessage")) {
            return
                bytes.concat(bytes4(0), keccak256(abi.encodePacked(POP_DOMAIN, chain, bls, xmss)));
        }
        if (eq(computation, "dirtyMessageTail")) {
            return bytes.concat(
                keccak256(abi.encodePacked(POP_DOMAIN, chain, bls, xmss)), bytes4(0xffffffff)
            );
        }
        bytes memory hashed;
        if (eq(computation, "noDomain")) hashed = abi.encodePacked(chain, bls, xmss);
        if (eq(computation, "noChainId")) hashed = abi.encodePacked(POP_DOMAIN, bls, xmss);
        if (eq(computation, "noBlsPubkey")) hashed = abi.encodePacked(POP_DOMAIN, chain, xmss);
        if (eq(computation, "noXmssPubkey")) hashed = abi.encodePacked(POP_DOMAIN, chain, bls);
        // The root alone (18 bytes), which is a hash of 130 bytes in place of 148.
        if (eq(computation, "noParameter")) {
            hashed = abi.encodePacked(POP_DOMAIN, chain, bls, LeanXmssBuilder.rootOf(xmss));
        }
        // Only the first 32 bytes of the 36-byte XMSS key (144 bytes in place of 148).
        if (eq(computation, "xmss32Bytes")) {
            hashed = abi.encodePacked(POP_DOMAIN, chain, bls, bytes32(xmss));
        }
        if (eq(computation, "zeroDomain")) hashed = abi.encodePacked(bytes32(0), chain, bls, xmss);
        if (eq(computation, "zeroChainId")) {
            hashed = abi.encodePacked(POP_DOMAIN, bytes32(0), bls, xmss);
        }
        if (eq(computation, "swappedKeys")) {
            hashed = abi.encodePacked(POP_DOMAIN, chain, xmss, bls);
        }
        if (eq(computation, "chainIdEightBytes")) {
            hashed = abi.encodePacked(POP_DOMAIN, uint64(block.chainid), bls, xmss);
        }
        if (eq(computation, "chainIdLittleEndian")) {
            bytes32 reversed;
            for (uint256 i; i < 32; i++) {
                reversed |= bytes32(chain[i]) >> (8 * (31 - i));
            }
            hashed = abi.encodePacked(POP_DOMAIN, reversed, bls, xmss);
        }
        // The BLS key in 64 bytes, with zeros after it, as the deposit contract hashes a key,
        // and with zeros before it, as the precompiles take a field element.
        if (eq(computation, "paddedBlsPubkey")) {
            hashed = abi.encodePacked(POP_DOMAIN, chain, bls, bytes16(0), xmss);
        }
        if (eq(computation, "leftPaddedBlsPubkey")) {
            hashed = abi.encodePacked(POP_DOMAIN, chain, bytes16(0), bls, xmss);
        }
        if (eq(computation, "domainNotHashed")) {
            hashed = abi.encodePacked(POP_DOMAIN_NAME, chain, bls, xmss);
        }
        if (eq(computation, "withPqData")) {
            hashed = abi.encodePacked(POP_DOMAIN, chain, bls, xmss, e.pqData);
        }
        if (eq(computation, "nextChainId")) {
            hashed = abi.encodePacked(POP_DOMAIN, block.chainid + 1, bls, xmss);
        }
        assertGt(hashed.length, 0, computation);
        return bytes.concat(keccak256(hashed), bytes4(0));
    }

    function eq(string memory a, string memory b) internal pure returns (bool) {
        return LeanXmssVectors.eq(a, b);
    }

    /// Each entry of `wrongMessage` is a signature at leaf 0 of what a wrong computation of `M`
    /// gives for its keys, which isn't `M`. It verifies for that message and not for `M`, so a
    /// contract that computes `M` in that way accepts it.
    function test_WrongMessagesAreTheWrongComputations() public view {
        string memory pop = file();
        string[18] memory names = [
            "noDomain",
            "noChainId",
            "noBlsPubkey",
            "noXmssPubkey",
            "noParameter",
            "zeroDomain",
            "zeroChainId",
            "swappedKeys",
            "chainIdEightBytes",
            "chainIdLittleEndian",
            "paddedBlsPubkey",
            "leftPaddedBlsPubkey",
            "domainNotHashed",
            "withPqData",
            "nextChainId",
            "xmss32Bytes",
            "leftPaddedMessage",
            "dirtyMessageTail"
        ];
        for (uint256 i; i < names.length; i++) {
            assertEq(name(pop, "wrongMessage", i), names[i]);
            Entry memory e = entry(pop, item("wrongMessage", i));
            assertEq(e.message, wrongMessage(names[i], e), names[i]);
            assertTrue(keccak256(e.message) != keccak256(popMessage(e)), names[i]);
            assertEq(e.leafIndex, 0, names[i]);
            assertTrue(verifies(e, e.message), names[i]);
            assertFalse(verifies(e, popMessage(e)), names[i]);
            assertFalse(e.registers, names[i]);
        }
    }

    // --- The requests that one check of the signature rejects ----------------------------------

    /// The two entries of `notCodeword` are right in everything but the codeword: the message is
    /// `M`, the leaf is 0, and the chains reach the root of the key, for a digest whose digits
    /// sum to 146 and to 148. Nothing else runs the codeword check of a contract alone.
    function test_NotCodewordOnlyFailsTheCodeword() public view {
        string memory pop = file();
        string[2] memory names = ["sum146", "sum148"];
        uint8[2] memory sums = [146, 148];
        for (uint256 i; i < names.length; i++) {
            assertEq(name(pop, "notCodeword", i), names[i]);
            Entry memory e = entry(pop, item("notCodeword", i));
            assertEq(e.message, popMessage(e), names[i]);
            assertEq(e.leafIndex, 0, names[i]);
            (bool codeword, uint256 sum, bytes18 reached) = checks(e);
            assertFalse(codeword, names[i]);
            assertEq(sum, sums[i], names[i]);
            assertEq(reached, LeanXmssBuilder.rootOf(e.xmssPubkey), names[i]);
            assertFalse(verifies(e, e.message), names[i]);
        }
    }

    /// The three entries of `wrongRoot` are right in everything but the root: the message is `M`,
    /// the leaf is 0 and the digest is a codeword. The root that the chains reach differs from
    /// the key's in every byte of its first 9-byte half and in no other, in every byte of its
    /// second 9-byte half and in no other, and for the third entry the key is 36 zero bytes.
    function test_WrongRootOnlyFailsTheRoot() public view {
        string memory pop = file();
        string[3] memory names = ["firstHalf", "lastHalf", "zeroKey"];
        for (uint256 i; i < names.length; i++) {
            assertEq(name(pop, "wrongRoot", i), names[i]);
            Entry memory e = entry(pop, item("wrongRoot", i));
            assertEq(e.message, popMessage(e), names[i]);
            assertEq(e.leafIndex, 0, names[i]);
            (bool codeword, uint256 sum, bytes18 reached) = checks(e);
            assertTrue(codeword, names[i]);
            assertEq(sum, LeanXmssBuilder.TARGET_SUM, names[i]);
            assertFalse(verifies(e, e.message), names[i]);

            bytes18 root = LeanXmssBuilder.rootOf(e.xmssPubkey);
            if (i == 2) {
                assertEq(e.xmssPubkey, new bytes(KEY_LENGTH));
                assertTrue(reached != bytes18(0));
                continue;
            }
            for (uint256 k; k < N; k++) {
                bool inTheHalf = (k < N / 2) == (i == 0);
                assertEq(reached[k] != root[k], inTheHalf, names[i]);
            }
        }
    }

    /// The two entries of `otherChain` are proofs for other chains: each signs, at leaf 0, the
    /// `M` of its keys on the chain whose ID it has, which isn't `M` on the chain of the file.
    /// The first ID has its high bit set in 8 bytes, for a contract that reads the chain ID on
    /// fewer bytes or as a signed number. The second is the first with 24 more bytes above it,
    /// for a contract that reads 8 bytes of it.
    function test_OtherChainProofsAreForTheirChain() public view {
        string memory pop = file();
        uint256 first = 0x8102030405060708;
        uint256 above = 0x0102030405060708090a0b0c0d0e0f101112131415161718 << 64;
        uint256[2] memory chains = [first, above | first];
        for (uint256 i; i < chains.length; i++) {
            string memory key = item("otherChain", i);
            assertEq(vm.parseJsonUint(pop, string.concat(key, ".chainId")), chains[i]);
            Entry memory e = entry(pop, key);
            assertEq(e.message, popMessage(e, chains[i]));
            assertTrue(keccak256(e.message) != keccak256(popMessage(e)));
            assertEq(e.leafIndex, 0);
            assertTrue(verifies(e, e.message));
            assertFalse(verifies(e, popMessage(e)));
            assertFalse(e.registers);
        }
    }
}
