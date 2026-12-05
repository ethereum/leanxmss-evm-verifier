// SPDX-License-Identifier: MIT
pragma solidity 0.8.38;

import {Test} from "forge-std/Test.sol";
import {Vm} from "forge-std/Vm.sol";
import {LeanXmssHarness, LeanXmssMemoryHarness, LeanXmssReferenceHarness} from "./LeanXmss.t.sol";
import {LeanXmssVectors} from "./helpers/LeanXmssVectors.sol";

/// Checks a verifier against the one written with loops, on signatures leanVM's cases don't have:
/// other leaf indices and other digits, and digests that are almost codewords. The verifier under
/// test is the one behind `verifies`. `LeanXmssReferenceTest`, at the end of this file, runs these
/// tests on the unrolled verifier, and `LeanXmssWrapperTest` on the one of sys-asm, which only
/// verifies at the reserved leaves of a key.
///
/// The tests build their signatures without a secret key, since verifying only recomputes a root:
/// the chain values and the siblings are random, and the public key has the root the reference
/// reaches. What costs is the randomizers. A layer's digest has to be a codeword, about one
/// digest in a million is one, and so finding a randomizer takes about 150M gas. The tests on
/// fixed cases have the randomizers they found before, as the counters of `validCounters` and
/// `fixedCounters`. The fuzz tests search for theirs, so they run twice by default and 250 times
/// with `FOUNDRY_PROFILE=deep`.
///
/// The fixed cases are the same 66 at each of three leaves: leaf zero, the last reserved leaf
/// and a reserved leaf between them. They are also `verify` cases in leanVM's format, in
/// `test/vectors/leaf0`, `test/vectors/leaf_last` and `test/vectors/leaf_mixed`. The registration
/// contracts of ethereum/sys-asm include a verifier that only verifies at the reserved leaves,
/// and its tests replay them. See `fixedCases`.
abstract contract AgainstReference is Test {
    uint256 internal constant SIGNATURE_LENGTH = 2404;
    uint256 internal constant TOP_LAYER = 1204;
    bytes32 internal constant LOW_HALF = bytes32(uint256(type(uint128).max));
    /// For `Search.past`: any of the twelve bits past the 58th digit is set.
    uint256 internal constant ANY_BIT = 0x10000;
    /// How many signatures `test_VerifiesWhatTheReferenceDoes` builds.
    uint256 internal constant VALID = 48;
    /// How many signatures `test_VerifiesAtTheFixedLeaves` builds at each leaf.
    uint256 internal constant FIXED_VALID = 4;
    /// How many signatures `test_VerifiesTheLastChainsAtEachDigit` builds at each leaf.
    uint256 internal constant LAST_CHAINS = 4;
    /// How many cases `closeCase` has at each leaf, half of them in each layer.
    uint256 internal constant CLOSE = 56;
    /// How many of the fixed cases at a leaf have randomizers of their own: the ones above.
    uint256 internal constant FIXED_SEARCHED = FIXED_VALID + LAST_CHAINS + CLOSE;
    /// How many fixed cases a leaf has: those and the two of `otherTop`.
    uint256 internal constant FIXED = FIXED_SEARCHED + 2;
    /// For `Wanted.last`: the digits of the last two chains are the ones in its low four bits.
    uint256 internal constant PINNED = 0x10;

    /// How many randomizers a search tries. A try takes about 160 gas, so the two searches of a
    /// signature take at most 800M of the 1,073M a test has. One search in ten gives up.
    uint256 internal tries = 2_500_000;

    /// A digest to look for: the digest of `signed`, the first `len` bytes of a word, after the
    /// address word `first`, with the randomizers from `from` up to `to`. `past` is what it has
    /// in the twelve bits past its 58th digit, read as a big-endian number, or `ANY_BIT`. Its 64
    /// digits sum to `sum`, or to anything else when `equal` is false. With `past` zero and a sum
    /// of 106 it is a codeword. A randomizer is the twelve bytes of `high` and then its counter.
    ///
    /// `mask` has the bits that `past` is compared on. They are the twelve past the 58th digit,
    /// and for a search that also asks for the digits of the last two chains, 56 and 57, the
    /// four bits before them too.
    struct Search {
        bytes32 first;
        bytes32 signed;
        uint256 len;
        uint256 past;
        uint256 sum;
        bool equal;
        uint256 from;
        uint256 to;
        bytes32 high;
        uint256 mask;
    }

    /// What the two searches of a signature look for, besides a codeword. `high` has the twelve
    /// bytes before the counter of each randomizer, the bottom layer's first. `last` is zero,
    /// or `PINNED` plus the digits that the last two chains have in both layers: the digit of
    /// chain 56 plus four times the one of chain 57.
    struct Wanted {
        bytes32[2] high;
        uint256 last;
    }

    /// A `verify` case: the name of its directory after `verify_` and the name of its leaf, the
    /// three fields of its input, and its output.
    struct Case {
        string name;
        bytes32 key;
        bytes32 message;
        bytes signature;
        bool output;
    }

    /// A digest that isn't a codeword and is close to one, in the layer `bottom` says, of a
    /// signature at `leaf`. The other fields are `Search`'s.
    struct Close {
        uint32 leaf;
        bool bottom;
        uint256 past;
        uint256 sum;
        bool equal;
    }

    LeanXmssReferenceHarness internal referenceHarness;

    /// The number of reserved leaves of a key. See `LeanXmssVectors.reservedLeaves`.
    uint32 internal reservedLeaves;

    /// Cases that verify, at the leaves where the verifier under test verifies: leanVM's, the
    /// seven signatures of `leanxmss_pop.json`, which leanVM signed, the signatures of
    /// `test_VerifiesAtTheFixedLeaves` at leaf zero, and the cases `drawn_<i>` of the reserved
    /// leaves, which leanVM signed at as many reserved leaves drawn from a hash. Four of the
    /// seven are at leaf zero, and the others are at leaf one, at the last reserved leaf and at
    /// the first one that isn't reserved.
    bytes32[] internal keys;
    bytes32[] internal messages;
    bytes[] internal signatures;

    function setUp() public virtual {
        referenceHarness = new LeanXmssReferenceHarness();
        reservedLeaves = LeanXmssVectors.reservedLeaves();
        LeanXmssVectors.VerifyCase[] memory cases = LeanXmssVectors.loadVerify();
        for (uint256 i; i < cases.length; i++) {
            if (!cases[i].expected) continue;
            add(bytes32(cases[i].publicKey), bytes32(cases[i].message), cases[i].signature);
        }
        string memory pop = vm.readFile(LeanXmssVectors.POP);
        string[7] memory proofs = [
            ".proofs[0]",
            ".proofs[1]",
            ".proofs[2]",
            ".noDomain",
            ".leafOne",
            ".lastReservedLeaf",
            ".notReservedLeaf"
        ];
        for (uint256 i; i < proofs.length; i++) {
            add(
                vm.parseJsonBytes32(pop, string.concat(proofs[i], ".xmssPubkey")),
                vm.parseJsonBytes32(pop, string.concat(proofs[i], ".message")),
                vm.parseJsonBytes(pop, string.concat(proofs[i], ".signature"))
            );
        }
        uint32[2][] memory counters = fixedCounters(fixedLeaves()[0]);
        for (uint256 i; i < FIXED_VALID; i++) {
            (, bytes32 key, bytes32 message, bytes memory sig,) = validAt(0, i, counters[i]);
            add(key, message, sig);
        }
        for (uint256 i; i < LeanXmssVectors.DRAWN_LEAVES; i++) {
            LeanXmssVectors.VerifyCase memory c = LeanXmssVectors.loadCase(
                string.concat(LeanXmssVectors.RESERVED, "/verify_reserved_drawn_", vm.toString(i))
            );
            add(bytes32(c.publicKey), bytes32(c.message), c.signature);
        }
    }

    /// Adds a case that verifies to `keys`, `messages` and `signatures`, if the verifier under
    /// test verifies at its leaf.
    function add(bytes32 key, bytes32 message, bytes memory sig) internal {
        assertTrue(referenceHarness.verify(key, message, sig));
        if (!verifiesAt(leafOf(sig))) return;
        keys.push(key);
        messages.push(message);
        signatures.push(sig);
    }

    // --- The verifier under test -------------------------------------------------------------

    /// Whether the verifier under test accepts the signature.
    function verifies(bytes32 key, bytes32 message, bytes memory sig)
        internal
        view
        virtual
        returns (bool);

    /// Whether the verifier under test verifies at `leaf`. At any other leaf it has to reject
    /// every signature, also the ones the reference accepts.
    function verifiesAt(uint32 leaf) internal view virtual returns (bool);

    // --- Signatures that verify --------------------------------------------------------------

    /// Both verifiers accept a signature built at each of these leaf indices, and agree on copies
    /// of it. The indices have zero and nonzero bytes in every place, and between `0x5a5a5a5a` and
    /// `0xa5a5a5a5` every node of both paths is once a left child and once a right one.
    ///
    /// The `VALID` signatures go over the indices more than once, with other digits each time,
    /// and together they take every arm: each of the 58 chains at each of the four digits, in
    /// both layers. The unrolled verifier has its own code for each chain, which branches on the
    /// digit, so every branch runs on a signature that verifies, whatever the other test vectors
    /// are. If a change to how the signatures are built leaves an arm out, raise `VALID` and
    /// print the counters again.
    ///
    /// The randomizers of these signatures are a counter alone, after twelve zero bytes.
    function test_VerifiesWhatTheReferenceDoes() public view {
        uint32[16] memory indices = leaves();
        uint32[2][VALID] memory counters = validCounters();
        Wanted memory plain;
        bool[4][58][2] memory taken;
        for (uint256 i; i < VALID; i++) {
            (
                uint32[2] memory used,
                bytes32 key,
                bytes32 message,
                bytes memory sig,
                uint256[2] memory digests
            ) = signatureAt(indices[i % indices.length], i, counters[i], plain);
            assertEq(used[1], counters[i][1]);
            check(key, message, sig, i);
            take(taken, digests);
        }
        assertEveryArm(taken);
    }

    /// Both verifiers accept each of the `FIXED_VALID` signatures at each fixed leaf, and agree
    /// on copies of them. At each leaf, together they take every arm of a verifier whose chains
    /// run in a loop over the bytes of the digest, which is how the one in sys-asm is written:
    /// each of the four positions of a chain in its byte at each of the four digits, in each
    /// layer.
    ///
    /// The randomizers of these have random bytes before their counter, and the first byte isn't
    /// zero. In the bottom one that is the byte after the leaf index, so a verifier that reads
    /// more than four bytes as the index rejects these signatures. A verifier that hashes less
    /// than the 16 bytes of a randomizer gets another digest.
    function test_VerifiesAtTheFixedLeaves() public view {
        LeanXmssVectors.FixedLeaf[3] memory fixedAt = fixedLeaves();
        for (uint256 f; f < fixedAt.length; f++) {
            uint32[2][] memory counters = fixedCounters(fixedAt[f]);
            bool[4][58][2] memory taken;
            for (uint256 i; i < FIXED_VALID; i++) {
                (
                    uint32[2] memory used,
                    bytes32 key,
                    bytes32 message,
                    bytes memory sig,
                    uint256[2] memory digests
                ) = validAt(fixedAt[f].leaf, i, counters[i]);
                assertEq(used[1], counters[i][1]);
                check(key, message, sig, i);
                take(taken, digests);
            }
            assertEveryLoopArm(taken);
        }
    }

    /// Both verifiers accept four signatures at each fixed leaf in which the last two chains, 56
    /// and 57, have each of the four digits, in both layers. A verifier whose chains run in a
    /// loop over the bytes of the digest, four chains in a pass, leaves the loop in the middle
    /// of its last pass, after those two chains. These signatures take that way out after each
    /// digit.
    function test_VerifiesTheLastChainsAtEachDigit() public view {
        LeanXmssVectors.FixedLeaf[3] memory fixedAt = fixedLeaves();
        for (uint256 f; f < fixedAt.length; f++) {
            uint32[2][] memory counters = fixedCounters(fixedAt[f]);
            bool[4][58][2] memory taken;
            for (uint256 i; i < LAST_CHAINS; i++) {
                (
                    uint32[2] memory used,
                    bytes32 key,
                    bytes32 message,
                    bytes memory sig,
                    uint256[2] memory digests
                ) = lastChainsAt(fixedAt[f].leaf, i, counters[FIXED_VALID + i]);
                assertEq(used[1], counters[FIXED_VALID + i][1]);
                check(key, message, sig, i);
                take(taken, digests);
            }
            assertLastChains(taken);
        }
    }

    /// The same at the leaf index of `leafOfRun` and with random contents, so with other digits
    /// in every run. The verifier under test has to reject the signature of a run at a leaf
    /// where it doesn't verify, which the reference accepts.
    ///
    /// A run builds a signature, so the contracts that run this test and the next slow one set
    /// how many runs they take, in `forge-config` lines. Forge doesn't read those lines from an
    /// inherited test, so each contract overrides the two tests to have them.
    function testFuzz_VerifiesWhatTheReferenceDoes(uint32 leaf, uint8 shape, uint256 salt)
        public
        view
        virtual
    {
        leaf = leafOfRun(leaf, shape);
        (uint32[2] memory used, bytes32 key, bytes32 message, bytes memory sig,) =
            signatureAt(leaf, salt, [uint32(0), 0], Wanted(highBytes(salt), 0));
        vm.assume(used[1] != 0);
        check(key, message, sig, salt);
    }

    /// The leaf of a run of `testFuzz_VerifiesWhatTheReferenceDoes`, from a random one. A
    /// quarter of the runs are at leaf zero, a quarter in the first tree, where only the top
    /// path is at index zero, and a quarter at the first leaf of a tree.
    function leafOfRun(uint32 leaf, uint8 shape) internal view virtual returns (uint32) {
        if (shape % 4 == 0) return 0;
        if (shape % 4 == 1) return leaf & 0xffff;
        if (shape % 4 == 2) return leaf & 0xffff0000;
        return leaf;
    }

    /// Both verifiers agree on the cases at the reserved leaves and past them, which leanVM
    /// signed under eight keys, and on copies of them. Every signature verifies, so the verifier
    /// under test accepts the ones at the leaves where it verifies.
    function test_AgreesOnTheReservedLeafCases() public view {
        LeanXmssVectors.VerifyCase[] memory cases =
            LeanXmssVectors.loadVerify(LeanXmssVectors.RESERVED);
        uint256 reserved;
        for (uint256 i; i < cases.length; i++) {
            LeanXmssVectors.VerifyCase memory c = cases[i];
            assertTrue(c.expected, c.name);
            if (leafOf(c.signature) < reservedLeaves) reserved++;
            this.checkInItsOwnCall(bytes32(c.publicKey), bytes32(c.message), c.signature, i);
        }
        assertGt(reserved, 0);
        assertGt(cases.length, reserved);
    }

    /// `check`, in a call of its own, so that a test of many cases doesn't keep the memory of
    /// every one of them.
    function checkInItsOwnCall(bytes32 key, bytes32 message, bytes calldata sig, uint256 salt)
        external
        view
    {
        check(key, message, sig, salt);
    }

    /// The top layer of a valid case gets other chain values and siblings. Its digest doesn't
    /// depend on them, so they reach another root, and the verifier under test accepts the case
    /// under the root the reference reaches.
    function testFuzz_ReachesTheReferenceRoot(uint256 which, bytes32 seed) public view {
        which = bound(which, 0, keys.length - 1);
        bytes memory sig = signatures[which];
        fill(sig, TOP_LAYER + 16, SIGNATURE_LENGTH, seed);
        (bool valid, bytes16 top) = referenceHarness.root(keys[which], messages[which], sig);
        assertTrue(valid);
        bytes32 key = bytes32(top) | (keys[which] & LOW_HALF);
        assertTrue(verifies(key, messages[which], sig));
        assertFalse(verifies(keys[which], messages[which], sig));
    }

    /// Checks that both verifiers accept a signature that verifies, and agree on copies of it.
    /// At a leaf where the verifier under test doesn't verify, it has to reject the signature
    /// and every copy.
    function check(bytes32 key, bytes32 message, bytes memory sig, uint256 salt) internal view {
        bool accepted = verifiesAt(leafOf(sig));
        assertTrue(referenceHarness.verify(key, message, sig));
        assertEq(verifies(key, message, sig), accepted);

        // Other chain values and siblings in the top layer, which keep its digest.
        for (uint256 round; round < 4; round++) {
            fill(sig, TOP_LAYER + 16, SIGNATURE_LENGTH, keccak256(abi.encode(salt, "top", round)));
            (bool valid, bytes16 top) = referenceHarness.root(key, message, sig);
            assertTrue(valid);
            assertFalse(verifies(key, message, sig));
            key = bytes32(top) | (key & LOW_HALF);
            assertEq(verifies(key, message, sig), accepted);
        }

        // A changed bit in the first value of each field of each layer, and four anywhere.
        uint256[10] memory offsets = [uint256(0), 20, 948, 1204, 1220, 2148, 0, 0, 0, 0];
        for (uint256 k; k < offsets.length; k++) {
            uint256 random = uint256(keccak256(abi.encode(salt, "bit", k)));
            if (k >= 6) offsets[k] = random % SIGNATURE_LENGTH;
            bytes1 bit = bytes1(uint8(1 << (random >> 248) % 8));
            sig[offsets[k]] ^= bit;
            assertFalse(referenceHarness.verify(key, message, sig));
            assertFalse(verifies(key, message, sig));
            sig[offsets[k]] ^= bit;
        }
        assertFalse(verifies(key ^ bytes32(uint256(1) << 128), message, sig));
        assertFalse(verifies(key ^ bytes32(uint256(1)), message, sig));
        assertFalse(verifies(key, message ^ bytes32(uint256(1)), sig));
        assertEq(verifies(key, message, sig), accepted);
    }

    // --- Digests that are almost codewords ---------------------------------------------------

    /// Both verifiers reject a signature that only the codeword check rejects. One layer's digest
    /// is a codeword and the other's is close to one, and the public key has the root that the
    /// chains and the paths reach anyway, so a verifier that let the digest through would accept.
    /// See `closeCase` for the cases, which each fixed leaf has.
    function test_RejectsADigestThatIsNotACodeword() public view {
        LeanXmssVectors.FixedLeaf[3] memory fixedAt = fixedLeaves();
        for (uint256 f; f < fixedAt.length; f++) {
            uint32[2][] memory counters = fixedCounters(fixedAt[f]);
            uint32 leaf = fixedAt[f].leaf;
            for (uint256 i; i < CLOSE; i++) {
                uint32[2] memory known = counters[FIXED_VALID + LAST_CHAINS + i];
                (uint32[2] memory used,,,) =
                    checkClose(closeCase(leaf, i), closeSalt(leaf, i), known);
                assertEq(used[1], known[1]);
            }
        }
    }

    /// The same with random contents and at the leaf index of `leafOfCloseRun`, where the
    /// verifier under test verifies. The digest is close to a codeword in one of six ways. Its
    /// digits past the 58th are zero and its sum is 105, 107, or anything but 106. Or its 64
    /// digits sum to 106 with some bit past the 58th set, or with exactly one of the twelve. Or
    /// exactly one of the twelve is set and its first 58 digits sum to 106.
    function testFuzz_RejectsADigestThatIsNotACodeword(uint8 kind, uint256 salt)
        public
        view
        virtual
    {
        Close memory c = Close(leafOfCloseRun(uint32(salt), kind), kind & 8 == 0, 0, 106, true);
        assertTrue(verifiesAt(c.leaf));
        uint256 bit = (salt >> 32) % 12;
        if (kind % 6 == 0) c.sum = 105;
        if (kind % 6 == 1) c.sum = 107;
        if (kind % 6 == 2) c.equal = false;
        if (kind % 6 == 3) c.past = ANY_BIT;
        if (kind % 6 == 4) c.past = pastBit(bit);
        if (kind % 6 == 5) (c.past, c.sum) = (pastBit(bit), 106 + pastValue(bit));
        (uint32[2] memory used,,,) = checkClose(c, salt, [uint32(0), 0]);
        vm.assume(used[1] != 0);
    }

    /// The leaf of a run of `testFuzz_RejectsADigestThatIsNotACodeword`, from a random one: leaf
    /// zero in half of the runs. The verifier under test has to verify at it, since at any
    /// other leaf it rejects the signature whatever its digests are.
    function leafOfCloseRun(uint32 leaf, uint8 kind) internal view virtual returns (uint32) {
        return kind & 4 == 0 ? 0 : leaf;
    }

    /// The cases of `test_RejectsADigestThatIsNotACodeword` at `leaf`: 28 digests, in the
    /// bottom layer and then in the top one. The first twelve have one of the twelve bits
    /// past the 58th digit set, and the 64 digits sum to 106. The thirteenth has any of those
    /// bits set. The next three have those bits zero and a sum of 105, of 107, and of anything
    /// but 106. The last twelve have one of the twelve bits set again, and the first 58 digits
    /// sum to 106.
    ///
    /// The two kinds with one bit set are for the two ways to write the check. In the first
    /// kind the first 58 digits sum to 105 or 104, so a check that only sums those rejects the
    /// digest whatever its test of the other digits does. The first kind catches a wrong test
    /// in a check that sums the 64 digits, and the second kind in one that sums the first 58.
    function closeCase(uint32 leaf, uint256 i) internal pure returns (Close memory c) {
        c = Close(leaf, i < CLOSE / 2, 0, 106, true);
        uint256 kind = i % (CLOSE / 2);
        if (kind < 12) c.past = pastBit(kind);
        if (kind == 12) c.past = ANY_BIT;
        if (kind == 13) c.sum = 105;
        if (kind == 14) c.sum = 107;
        if (kind == 15) c.equal = false;
        if (kind >= 16) (c.past, c.sum) = (pastBit(kind - 16), 106 + pastValue(kind - 16));
    }

    /// The salt that case `i` of `closeCase` at `leaf` is built from.
    function closeSalt(uint32 leaf, uint256 i) internal pure returns (uint256) {
        return fixedSalt(leaf, "close", 0) + i;
    }

    /// The name of case `i` of `closeCase` in `fixedCases`.
    function closeName(uint256 i) internal pure returns (string memory) {
        string memory layer = i < CLOSE / 2 ? "bottom_" : "top_";
        uint256 kind = i % (CLOSE / 2);
        if (kind < 12) return string.concat("past_all_106_", layer, pastName(kind));
        if (kind == 12) return string.concat("past_all_106_", layer, "any");
        if (kind == 13) return string.concat("sum_", layer, "105");
        if (kind == 14) return string.concat("sum_", layer, "107");
        if (kind == 15) return string.concat("sum_", layer, "not_106");
        return string.concat("past_first_106_", layer, pastName(kind - 16));
    }

    /// One of the twelve bits past the 58th digit: of the last byte of the digest, then of the
    /// high half of the one before. The first eight are the two bits of digits 60 to 63, and the
    /// last four the two of digits 58 and 59.
    function pastBit(uint256 bit) internal pure returns (uint256) {
        return bit < 8 ? 1 << bit : 1 << (bit + 4);
    }

    /// What the digit of `pastBit(bit)` is when only that bit is set: 1 or 2.
    function pastValue(uint256 bit) internal pure returns (uint256) {
        return 1 + bit % 2;
    }

    /// `digit_<n>_is_<v>`, for the digit that has `pastBit(bit)` and what that bit makes it.
    function pastName(uint256 bit) internal pure returns (string memory) {
        uint256 digit = bit < 8 ? 60 + bit / 2 : 58 + (bit - 8) / 2;
        return string.concat("digit_", vm.toString(digit), "_is_", vm.toString(pastValue(bit)));
    }

    /// Builds the signature of case `c` from `salt` and checks that both verifiers reject it.
    /// `counters` has its two randomizers, or zeros to search for them. Returns the ones used,
    /// or zeros when a search gave up, and the case: the public key, the message and the
    /// signature.
    function checkClose(Close memory c, uint256 salt, uint32[2] memory counters)
        internal
        view
        returns (uint32[2] memory used, bytes32 key, bytes32 message, bytes memory sig)
    {
        sig = new bytes(SIGNATURE_LENGTH);
        fill(sig, 0, SIGNATURE_LENGTH, bytes32(salt));
        writeIndex(sig, c.leaf);
        key = keccak256(abi.encode(salt, "key"));
        message = keccak256(abi.encode(salt, "message"));
        bytes32[2] memory high = highBytes(salt);

        Search memory s = digestOf(key, 0, c.leaf, message, 32, high[0]);
        if (c.bottom) (s.past, s.sum, s.equal) = (c.past, c.sum, c.equal);
        (used[0],) = find(s, counters[0]);
        if (used[0] == 0) return ([uint32(0), 0], key, message, sig);
        write16(sig, 4, randomizer(high[0], used[0]));
        (, bytes16 bottom,,) = referenceHarness.roots(key, message, sig);
        s = digestOf(key, 1, c.leaf >> 16, bottom, 16, high[1]);
        if (!c.bottom) (s.past, s.sum, s.equal) = (c.past, c.sum, c.equal);
        (used[1],) = find(s, counters[1]);
        if (used[1] == 0) return ([uint32(0), 0], key, message, sig);
        write16(sig, TOP_LAYER, randomizer(high[1], used[1]));

        (bool bottomValid,, bool topValid, bytes16 root) = referenceHarness.roots(key, message, sig);
        assertEq(bottomValid, !c.bottom);
        assertEq(topValid, c.bottom);
        key = bytes32(root) | (key & LOW_HALF);
        assertFalse(referenceHarness.verify(key, message, sig));
        assertFalse(verifies(key, message, sig));
    }

    // --- Changed bits ------------------------------------------------------------------------

    /// One changed bit anywhere in a valid case makes both verifiers reject it.
    function testFuzz_RejectsWhatTheReferenceDoes(uint256 which, uint256 position, uint8 bit)
        public
        view
    {
        which = bound(which, 0, keys.length - 1);
        position = bound(position, 0, 64 + SIGNATURE_LENGTH - 1);
        bytes32 key = keys[which];
        bytes32 message = messages[which];
        bytes memory sig = signatures[which];
        bytes1 flip = bytes1(uint8(1 << (bit % 8)));
        if (position < 32) key ^= bytes32(flip) >> (8 * position);
        else if (position < 64) message ^= bytes32(flip) >> (8 * (position - 32));
        else sig[position - 64] ^= flip;
        assertFalse(referenceHarness.verify(key, message, sig));
        assertFalse(verifies(key, message, sig));
    }

    // --- The fixed cases ---------------------------------------------------------------------

    /// The leaves of the fixed cases: leaf zero, the last reserved leaf and a reserved leaf
    /// between them.
    function fixedLeaves() internal view returns (LeanXmssVectors.FixedLeaf[3] memory) {
        return LeanXmssVectors.fixedLeaves(reservedLeaves);
    }

    /// The `verify` cases at a fixed leaf, after checking that both verifiers give the output
    /// of each one. First the signatures of `test_VerifiesAtTheFixedLeaves` and the ones of
    /// `test_VerifiesTheLastChainsAtEachDigit`, which verify. Then the two cases of `otherTop`.
    /// Then the cases of `closeCase`, which only the codeword check rejects.
    ///
    /// `counters` has the two randomizers of each case that has its own, in that order, or
    /// zeros to search for them.
    function fixedCases(LeanXmssVectors.FixedLeaf memory fixedAt, uint32[2][] memory counters)
        internal
        view
        returns (Case[] memory cases)
    {
        uint32 leaf = fixedAt.leaf;
        assertTrue(verifiesAt(leaf));
        assertEq(counters.length, FIXED_SEARCHED);
        cases = new Case[](FIXED);
        uint256 n;
        uint256 k;
        for (uint256 i; i < FIXED_VALID; i++) {
            (uint32[2] memory used, bytes32 key, bytes32 message, bytes memory sig,) =
                validAt(leaf, i, counters[k++]);
            assertTrue(used[1] != 0);
            cases[n++] = Case(string.concat("valid_", vm.toString(i)), key, message, sig, true);
        }
        for (uint256 i; i < LAST_CHAINS; i++) {
            (uint32[2] memory used, bytes32 key, bytes32 message, bytes memory sig,) =
                lastChainsAt(leaf, i, counters[k++]);
            assertTrue(used[1] != 0);
            string memory name = string.concat("last_chains_", vm.toString(i));
            cases[n++] = Case(name, key, message, sig, true);
        }
        (cases[n], cases[n + 1]) = otherTop(cases[0], leaf);
        n += 2;
        for (uint256 i; i < CLOSE; i++) {
            (uint32[2] memory used, bytes32 key, bytes32 message, bytes memory sig) =
                checkClose(closeCase(leaf, i), closeSalt(leaf, i), counters[k++]);
            assertTrue(used[1] != 0);
            cases[n++] = Case(closeName(i), key, message, sig, false);
        }
        for (uint256 i; i < cases.length; i++) {
            Case memory c = cases[i];
            assertEq(leafOf(c.signature), leaf, c.name);
            assertEq(referenceHarness.verify(c.key, c.message, c.signature), c.output, c.name);
            assertEq(verifies(c.key, c.message, c.signature), c.output, c.name);
        }
    }

    /// The names of the fixed cases that have randomizers of their own, in the order of
    /// `fixedCases`.
    function searchedNames() internal pure returns (string[] memory names) {
        names = new string[](FIXED_SEARCHED);
        uint256 n;
        for (uint256 i; i < FIXED_VALID; i++) {
            names[n++] = string.concat("valid_", vm.toString(i));
        }
        for (uint256 i; i < LAST_CHAINS; i++) {
            names[n++] = string.concat("last_chains_", vm.toString(i));
        }
        for (uint256 i; i < CLOSE; i++) {
            names[n++] = closeName(i);
        }
    }

    /// The counters of the two randomizers of each fixed case at a leaf that has its own, in
    /// the order of `fixedCases`. At leaf zero they are in the tables at the end of this
    /// contract. The other two leaves depend on the number of reserved leaves, so their counters
    /// are read from the randomizers in the files of their cases, which the tests check against
    /// the cases they build. Writing those files searches for the counters.
    function fixedCounters(LeanXmssVectors.FixedLeaf memory fixedAt)
        internal
        view
        returns (uint32[2][] memory counters)
    {
        counters = new uint32[2][](FIXED_SEARCHED);
        if (fixedAt.leaf == 0) {
            uint32[2][FIXED_VALID] memory valid = leafZeroCounters();
            uint32[2][LAST_CHAINS] memory last = lastChainsCounters();
            uint32[2][CLOSE] memory close = closeCounters();
            uint256 n;
            for (uint256 i; i < FIXED_VALID; i++) {
                counters[n++] = valid[i];
            }
            for (uint256 i; i < LAST_CHAINS; i++) {
                counters[n++] = last[i];
            }
            for (uint256 i; i < CLOSE; i++) {
                counters[n++] = close[i];
            }
            return counters;
        }
        string[] memory names = searchedNames();
        for (uint256 i; i < names.length; i++) {
            string memory dir = LeanXmssVectors.fixedCaseDir(fixedAt, names[i]);
            require(
                vm.exists(string.concat(dir, "/data.yaml")),
                string.concat(dir, " is missing: write the fixed cases again")
            );
            counters[i] = countersOf(LeanXmssVectors.loadCase(dir).signature);
        }
    }

    /// The counters of the two randomizers of a signature: the last four bytes of each one.
    function countersOf(bytes memory sig) internal pure returns (uint32[2] memory counters) {
        for (uint256 b; b < 4; b++) {
            counters[0] = (counters[0] << 8) | uint8(sig[16 + b]);
            counters[1] = (counters[1] << 8) | uint8(sig[TOP_LAYER + 12 + b]);
        }
    }

    /// Two cases from the valid case `first` at `leaf`, as in `testFuzz_ReachesTheReferenceRoot`.
    /// Its top layer gets other chain values and siblings, which keep the layer's digest and
    /// reach another root. The signature verifies under that root, and doesn't under the old
    /// one.
    function otherTop(Case memory first, uint32 leaf)
        internal
        view
        returns (Case memory newRoot, Case memory oldRoot)
    {
        bytes memory sig = bytes.concat(first.signature);
        bytes32 seed = bytes32(fixedSalt(leaf, "other top", uint256(keccak256("other top layer"))));
        fill(sig, TOP_LAYER + 16, SIGNATURE_LENGTH, seed);
        (bool valid, bytes16 top) = referenceHarness.root(first.key, first.message, sig);
        assertTrue(valid);
        bytes32 key = bytes32(top) | (first.key & LOW_HALF);
        newRoot = Case("other_top_new_root", key, first.message, sig, true);
        oldRoot = Case("other_top_old_root", first.key, first.message, sig, false);
    }

    /// The salt that the first fixed case of a kind at `leaf` is built from. The cases at leaf
    /// zero are older than the ones at the other leaves, and keep the salts they had.
    function fixedSalt(uint32 leaf, string memory kind, uint256 atLeafZero)
        internal
        pure
        returns (uint256)
    {
        return leaf == 0 ? atLeafZero : uint256(keccak256(abi.encode(kind, leaf)));
    }

    /// The `data.yaml` of a case, in the flat form of leanVM's `verify` cases, which the loaders
    /// here and in sys-asm split on its quotes.
    function yaml(Case memory c) internal pure returns (string memory) {
        return string.concat(
            "input:\n  public_key: '",
            vm.toString(c.key),
            "'\n  message: '",
            vm.toString(c.message),
            "'\n  signature: '",
            vm.toString(c.signature),
            "'\noutput: ",
            c.output ? "true" : "false",
            "\n"
        );
    }

    // --- Building signatures -----------------------------------------------------------------

    /// A public key, a message and a signature at `leaf` that verifies, from `salt`. `counters`
    /// has its two randomizers, or zeros to search for them, and `wanted` what the searches
    /// look for. Returns the counters used, the second one zero when a search gave up, and the
    /// digests of the bottom and of the top layer.
    function signatureAt(uint32 leaf, uint256 salt, uint32[2] memory counters, Wanted memory wanted)
        internal
        view
        returns (
            uint32[2] memory used,
            bytes32 key,
            bytes32 message,
            bytes memory sig,
            uint256[2] memory digests
        )
    {
        sig = new bytes(SIGNATURE_LENGTH);
        fill(sig, 0, SIGNATURE_LENGTH, bytes32(salt));
        writeIndex(sig, leaf);
        key = keccak256(abi.encode(salt, "key"));
        message = keccak256(abi.encode(salt, "message"));

        (used[0], digests[0]) = find(searchOf(key, 0, leaf, message, wanted), counters[0]);
        if (used[0] == 0) return (used, key, message, sig, digests);
        write16(sig, 4, randomizer(wanted.high[0], used[0]));
        (bool valid, bytes16 bottom) = referenceHarness.bottomRoot(key, message, sig);
        assertTrue(valid);
        (used[1], digests[1]) = find(searchOf(key, 1, leaf, bottom, wanted), counters[1]);
        if (used[1] == 0) return (used, key, message, sig, digests);
        write16(sig, TOP_LAYER, randomizer(wanted.high[1], used[1]));
        bytes16 top;
        (valid, top) = referenceHarness.root(key, message, sig);
        assertTrue(valid);
        key = bytes32(top) | (key & LOW_HALF);
    }

    /// Signature `i` of `test_VerifiesAtTheFixedLeaves` at `leaf`, as `signatureAt` returns it.
    /// Its randomizers have the bytes of `highBytes` before their counters.
    function validAt(uint32 leaf, uint256 i, uint32[2] memory counters)
        internal
        view
        returns (
            uint32[2] memory used,
            bytes32 key,
            bytes32 message,
            bytes memory sig,
            uint256[2] memory digests
        )
    {
        uint256 salt = fixedSalt(leaf, "valid", uint256(keccak256("valid at leaf zero"))) + i;
        (used, key, message, sig, digests) =
            signatureAt(leaf, salt, counters, Wanted(highBytes(salt), 0));
        if (used[1] == 0) return (used, key, message, sig, digests);
        assertTrue(sig[4] != 0 && sig[TOP_LAYER] != 0);
    }

    /// Signature `i` of `test_VerifiesTheLastChainsAtEachDigit` at `leaf`, as `signatureAt`
    /// returns it. In both layers chain 56 has the digit `i` and chain 57 the digit `3 - i`.
    function lastChainsAt(uint32 leaf, uint256 i, uint32[2] memory counters)
        internal
        view
        returns (
            uint32[2] memory used,
            bytes32 key,
            bytes32 message,
            bytes memory sig,
            uint256[2] memory digests
        )
    {
        uint256 salt = fixedSalt(
            leaf, "last chains", uint256(keccak256("last chains at leaf zero"))
        ) + i;
        Wanted memory wanted = Wanted(highBytes(salt), PINNED | i | ((3 - i) << 2));
        return signatureAt(leaf, salt, counters, wanted);
    }

    /// The search for the codeword of layer `layer` of a signature at `leaf`, with what `wanted`
    /// asks for. The bottom layer signs the 32 bytes of the message with the key of the leaf, and
    /// the top one the 16 of the bottom root with the key of the tree. Chain 56 has its digit at
    /// bit 8 of the digest and chain 57 at bit 10.
    function searchOf(bytes32 key, uint256 layer, uint32 leaf, bytes32 signed, Wanted memory wanted)
        internal
        pure
        returns (Search memory s)
    {
        s = layer == 0
            ? digestOf(key, 0, leaf, signed, 32, wanted.high[0])
            : digestOf(key, 1, leaf >> 16, signed, 16, wanted.high[1]);
        if (wanted.last & PINNED != 0) (s.mask, s.past) = (0xffff, (wanted.last & 0xf) << 8);
    }

    /// The twelve bytes before the counter in each randomizer of a signature built from `salt`,
    /// the bottom layer's first. The first byte of each isn't zero.
    function highBytes(uint256 salt) internal pure returns (bytes32[2] memory high) {
        for (uint256 layer; layer < 2; layer++) {
            bytes12 random = bytes12(keccak256(abi.encode(salt, "randomizer", layer)));
            high[layer] = bytes32(random | bytes12(bytes1(0x01)));
        }
    }

    /// The randomizer that `search` hashes for `counter`: the twelve bytes of `high` and then the
    /// counter.
    function randomizer(bytes32 high, uint32 counter) internal pure returns (bytes16) {
        return bytes16(high) | bytes16(uint128(counter));
    }

    /// The leaf index of a signature.
    function leafOf(bytes memory sig) internal pure returns (uint32 leaf) {
        for (uint256 b; b < 4; b++) {
            leaf |= uint32(uint8(sig[b])) << uint32(8 * b);
        }
    }

    /// The leaf index, little-endian.
    function writeIndex(bytes memory sig, uint32 leaf) internal pure {
        for (uint256 b; b < 4; b++) {
            sig[b] = bytes1(uint8(leaf >> (8 * b)));
        }
    }

    /// Writes random bytes from `seed` over `sig[from:to]`.
    function fill(bytes memory sig, uint256 from, uint256 to, bytes32 seed) internal pure {
        for (uint256 i = from; i < to; i += 32) {
            bytes32 word = keccak256(abi.encode(seed, i));
            for (uint256 b; b < 32 && i + b < to; b++) {
                sig[i + b] = word[b];
            }
        }
    }

    function write16(bytes memory sig, uint256 offset, bytes16 value) internal pure {
        for (uint256 b; b < 16; b++) {
            sig[offset + b] = value[b];
        }
    }

    /// The search for a codeword at key `index` of layer `layer`, with `high` before the counter
    /// of a randomizer: the digest's address word has the type 12, the layer's flag and the
    /// index, little-endian.
    function digestOf(
        bytes32 key,
        uint256 layer,
        uint32 index,
        bytes32 signed,
        uint256 len,
        bytes32 high
    ) internal pure returns (Search memory s) {
        uint256 lo = index;
        lo = ((lo & 0xff) << 24) | ((lo & 0xff00) << 8) | ((lo >> 8) & 0xff00) | (lo >> 24);
        s.first = bytes32((uint256(key) << 128) | (lo << 96) | (layer << 79) | (12 << 64));
        (s.signed, s.len, s.sum, s.equal, s.high, s.mask) = (signed, len, 106, true, high, 0xf0ff);
    }

    /// Marks in `taken` the digit that each chain has in the digest of each layer. A digest is
    /// the big-endian number `search` reads, so chain `i` has its digit at bit
    /// `120 - 8 * (i / 4) + 2 * (i % 4)`.
    function take(bool[4][58][2] memory taken, uint256[2] memory digests) internal pure {
        for (uint256 layer; layer < 2; layer++) {
            for (uint256 i; i < 58; i++) {
                taken[layer][i][(digests[layer] >> (120 - 8 * (i / 4) + 2 * (i % 4))) & 3] = true;
            }
        }
    }

    /// Fails unless `taken` has every digit of every chain of both layers.
    function assertEveryArm(bool[4][58][2] memory taken) internal pure {
        for (uint256 layer; layer < 2; layer++) {
            for (uint256 chain; chain < 58; chain++) {
                for (uint256 digit; digit < 4; digit++) {
                    if (taken[layer][chain][digit]) continue;
                    revert(
                        string.concat(
                            "no signature has digit ",
                            vm.toString(digit),
                            " at chain ",
                            vm.toString(chain),
                            layer == 0 ? " of the bottom layer" : " of the top layer"
                        )
                    );
                }
            }
        }
    }

    /// Fails unless `taken` has every arm of a verifier whose chains run in a loop over the bytes
    /// of the digest: each of the four positions of a chain in its byte, which is the chain's
    /// index modulo 4, at each of the four digits, in each layer.
    function assertEveryLoopArm(bool[4][58][2] memory taken) internal pure {
        for (uint256 layer; layer < 2; layer++) {
            for (uint256 position; position < 4; position++) {
                for (uint256 digit; digit < 4; digit++) {
                    bool found;
                    for (uint256 chain = position; chain < 58; chain += 4) {
                        found = found || taken[layer][chain][digit];
                    }
                    if (found) continue;
                    revert(
                        string.concat(
                            "no signature has digit ",
                            vm.toString(digit),
                            " at position ",
                            vm.toString(position),
                            layer == 0 ? " of the bottom layer" : " of the top layer"
                        )
                    );
                }
            }
        }
    }

    /// Fails unless `taken` has each of the four digits at each of the last two chains, in each
    /// layer.
    function assertLastChains(bool[4][58][2] memory taken) internal pure {
        for (uint256 layer; layer < 2; layer++) {
            for (uint256 chain = 56; chain < 58; chain++) {
                for (uint256 digit; digit < 4; digit++) {
                    assertTrue(taken[layer][chain][digit]);
                }
            }
        }
    }

    /// The counter of a randomizer that gives the digest `s` asks for, and that digest. The
    /// counter is `known` when that isn't zero, after checking that it does. Otherwise it's the
    /// first one found, or zero.
    function find(Search memory s, uint32 known) internal view returns (uint32, uint256) {
        if (known != 0) {
            (s.from, s.to) = (known, uint256(known) + 1);
            (uint32 found, uint256 digest) = search(s);
            assertEq(found, known);
            return (found, digest);
        }
        (s.from, s.to) = (1, tries);
        return search(s);
    }

    /// The first counter from `s.from` up to `s.to` that gives the digest `s` asks for, or zero,
    /// and that digest as the big-endian number its 16 bytes read as. The randomizer is the
    /// counter as a 16-byte number, with the twelve bytes of `s.high` over its high ones.
    function search(Search memory s) internal pure returns (uint32 found, uint256 digest) {
        assembly ("memory-safe") {
            let mem := mload(0x40)
            mstore(mem, mload(s))
            mstore(add(mem, 0x20), mload(add(s, 0x20)))
            let len := mload(add(s, 0x40))
            let slot := add(mem, add(0x20, len))
            let size := add(0x30, len)
            let high := mload(add(s, 0x100))
            // The digits past the 58th are the last twelve bits of the digest as a little-endian
            // integer: the high half of its 15th byte and its 16th.
            let mask := mload(add(s, 0x120))
            let past := mload(add(s, 0x60))
            let any := eq(past, ANY_BIT)
            if any {
                mask := 0
                past := 0
            }
            let to := mload(add(s, 0xe0))
            for { let i := mload(add(s, 0xc0)) } lt(i, to) { i := add(i, 1) } {
                mstore(slot, or(high, shl(128, i)))
                let d := shr(128, keccak256(mem, size))
                if xor(and(d, mask), past) { continue }
                if any { if iszero(and(d, 0xf0ff)) { continue } }
                let total := 0
                for { let k := 0 } lt(k, 128) { k := add(k, 2) } {
                    total := add(total, and(shr(k, d), 3))
                }
                if eq(eq(total, mload(add(s, 0x80))), mload(add(s, 0xa0))) {
                    found := i
                    digest := d
                    break
                }
            }
        }
    }

    // --- The randomizers of the fixed cases --------------------------------------------------

    /// The leaf indices of `test_VerifiesWhatTheReferenceDoes`.
    function leaves() internal pure returns (uint32[16] memory) {
        return [
            uint32(0),
            0x00000001,
            0x000000ff,
            0x00000100,
            0x00008000,
            0x0000ffff,
            0x00010000,
            0x0001ffff,
            0x00ff00ff,
            0x12345678,
            0x5a5a5a5a,
            0x80000000,
            0xa5a5a5a5,
            0xdeadbeef,
            0xfffeffff,
            0xfffffffe
        ];
    }

    function row(string memory table, uint32[2] memory used) internal pure returns (string memory) {
        return
            string.concat(
                table, " [uint32(", vm.toString(used[0]), "), ", vm.toString(used[1]), "],"
            );
    }

    /// The counters of the bottom and of the top randomizer of each signature of
    /// `test_VerifiesWhatTheReferenceDoes`.
    function validCounters() internal pure returns (uint32[2][VALID] memory) {
        return [
            [uint32(2695084), 343541],
            [uint32(2138992), 401684],
            [uint32(2280669), 1054436],
            [uint32(610365), 957511],
            [uint32(203619), 665112],
            [uint32(1353864), 1288234],
            [uint32(458914), 243415],
            [uint32(135144), 487793],
            [uint32(598072), 3094723],
            [uint32(850033), 1996667],
            [uint32(38733), 1819827],
            [uint32(1716288), 518304],
            [uint32(173373), 1657026],
            [uint32(571788), 718385],
            [uint32(128256), 360633],
            [uint32(662423), 68698],
            [uint32(664093), 244996],
            [uint32(317582), 12139],
            [uint32(1794503), 940909],
            [uint32(330930), 1435973],
            [uint32(4021564), 554705],
            [uint32(3183805), 814670],
            [uint32(619947), 48576],
            [uint32(626114), 1376977],
            [uint32(2825853), 1947525],
            [uint32(746984), 2572609],
            [uint32(1049018), 261872],
            [uint32(825878), 1335977],
            [uint32(1588021), 472364],
            [uint32(1911069), 2217210],
            [uint32(3696912), 1392159],
            [uint32(173151), 239022],
            [uint32(456565), 535268],
            [uint32(2997979), 249573],
            [uint32(1288401), 2522230],
            [uint32(2898057), 656628],
            [uint32(65240), 270264],
            [uint32(2155557), 5492],
            [uint32(1475934), 2316022],
            [uint32(1645798), 1244858],
            [uint32(1557027), 2608737],
            [uint32(897959), 2339476],
            [uint32(766890), 867627],
            [uint32(559600), 344280],
            [uint32(1815781), 628991],
            [uint32(624254), 80368],
            [uint32(51928), 1661229],
            [uint32(137895), 259966]
        ];
    }

    /// The same for each signature of `test_VerifiesAtTheFixedLeaves` at leaf zero.
    function leafZeroCounters() internal pure returns (uint32[2][FIXED_VALID] memory) {
        return [
            [uint32(209965), 300680],
            [uint32(1252103), 662079],
            [uint32(689844), 484548],
            [uint32(2618772), 40197]
        ];
    }

    /// The same for each signature of `test_VerifiesTheLastChainsAtEachDigit` at leaf zero.
    function lastChainsCounters() internal pure returns (uint32[2][LAST_CHAINS] memory) {
        return [
            [uint32(15651318), 34922898],
            [uint32(16472717), 2757303],
            [uint32(6218621), 7366175],
            [uint32(2837731), 23605014]
        ];
    }

    /// The same for each case of `test_RejectsADigestThatIsNotACodeword` at leaf zero.
    function closeCounters() internal pure returns (uint32[2][CLOSE] memory) {
        return [
            [uint32(1066788), 1368606],
            [uint32(727453), 463494],
            [uint32(383222), 2062000],
            [uint32(401900), 1236317],
            [uint32(415886), 1284757],
            [uint32(183659), 368592],
            [uint32(500269), 1819450],
            [uint32(814492), 1842987],
            [uint32(177978), 1073262],
            [uint32(140614), 704790],
            [uint32(225441), 1836822],
            [uint32(59921), 526831],
            [uint32(152), 690545],
            [uint32(1091611), 15128],
            [uint32(20097), 277544],
            [uint32(7588), 183414],
            [uint32(4984414), 1826891],
            [uint32(4843072), 143000],
            [uint32(426795), 279890],
            [uint32(226171), 1422684],
            [uint32(405295), 493273],
            [uint32(2419661), 874505],
            [uint32(783853), 694852],
            [uint32(1603126), 1741489],
            [uint32(521227), 318544],
            [uint32(870893), 1171882],
            [uint32(1507848), 1455729],
            [uint32(195822), 2766511],
            [uint32(805046), 940315],
            [uint32(1813955), 957657],
            [uint32(176019), 289588],
            [uint32(182949), 164146],
            [uint32(563128), 73990],
            [uint32(428980), 802963],
            [uint32(808124), 82905],
            [uint32(419859), 388181],
            [uint32(695240), 233740],
            [uint32(75498), 40264],
            [uint32(3989810), 87308],
            [uint32(3466048), 23866],
            [uint32(968642), 10],
            [uint32(465069), 1450888],
            [uint32(476972), 387576],
            [uint32(816326), 1613],
            [uint32(3457089), 1013142],
            [uint32(532216), 2679043],
            [uint32(37272), 3240978],
            [uint32(555094), 2191037],
            [uint32(2502897), 2717913],
            [uint32(938158), 503701],
            [uint32(681515), 3621324],
            [uint32(583939), 47902],
            [uint32(614526), 733188],
            [uint32(635765), 808059],
            [uint32(442349), 342127],
            [uint32(2172917), 77822]
        ];
    }
}

/// Runs the tests of `AgainstReference` on the unrolled verifier, which verifies at every leaf.
/// It also checks the verifier with memory allocated by the caller, and has the tests that
/// write: the files of the fixed cases, and the counters of the ones at leaf zero.
contract LeanXmssReferenceTest is AgainstReference {
    LeanXmssHarness internal harness;
    LeanXmssMemoryHarness internal memoryHarness;

    function setUp() public override {
        super.setUp();
        harness = new LeanXmssHarness();
        memoryHarness = new LeanXmssMemoryHarness();
        // leanVM's four, the seven of `leanxmss_pop.json`, the four built here and the ones at
        // drawn reserved leaves.
        assertEq(keys.length, 15 + LeanXmssVectors.DRAWN_LEAVES);
    }

    function verifies(bytes32 key, bytes32 message, bytes memory sig)
        internal
        view
        override
        returns (bool)
    {
        return harness.verify(key, message, sig);
    }

    function verifiesAt(uint32) internal pure override returns (bool) {
        return true;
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

    /// `verify` works at fixed memory addresses. With memory allocated up to before, at and past
    /// the end of what it uses, it gives the same result and leaves that memory as it was, which
    /// the harness checks.
    function test_LeavesAllocatedMemoryAsItWas() public view {
        uint16[7] memory sizes = [0, 1, 0x100, 0x530, 0x550, 0x551, 0x1000];
        for (uint256 i; i < keys.length; i++) {
            for (uint256 k; k < sizes.length; k++) {
                assertTrue(memoryHarness.verify(keys[i], messages[i], signatures[i], sizes[k]));
                bytes32 other = messages[i] ^ bytes32(uint256(1));
                assertFalse(memoryHarness.verify(keys[i], other, signatures[i], sizes[k]));
            }
        }
        // A signature that reaches the top layer and fails there.
        bytes memory sig = signatures[0];
        sig[TOP_LAYER + 16] ^= 0x01;
        assertFalse(memoryHarness.verify(keys[0], messages[0], sig, 0x100));
    }

    /// The fixed cases at leaf zero are the files of `test/vectors/leaf0/verify`, one directory
    /// per case, which sys-asm copies for the tests of its verifier. A file that isn't the one
    /// built here fails, and so does a directory that isn't a case. To write the files again,
    /// after a change to the cases:
    ///   LEANXMSS_WRITE_VECTORS=true forge test --match-test test_LeafZeroCasesAreCommitted
    function test_LeafZeroCasesAreCommitted() public {
        checkCommitted(fixedLeaves()[0]);
    }

    /// The same for the fixed cases at the last reserved leaf, in `test/vectors/leaf_last/verify`.
    /// Their randomizers are in the files and nowhere else, so writing the files searches for
    /// them, which takes a few minutes and about 40B gas for a leaf, more than a test has. After
    /// a change to the cases or to the number of reserved leaves:
    ///   LEANXMSS_WRITE_VECTORS=true FOUNDRY_GAS_LIMIT=200000000000 \
    ///     forge test --match-test CasesAreCommitted
    function test_LastLeafCasesAreCommitted() public {
        checkCommitted(fixedLeaves()[1]);
    }

    /// The same for the fixed cases at the leaf between them, in `test/vectors/leaf_mixed/verify`.
    function test_MixedLeafCasesAreCommitted() public {
        checkCommitted(fixedLeaves()[2]);
    }

    /// Checks that the directory of the fixed cases at a leaf has the cases built here and no
    /// other directory. With `LEANXMSS_WRITE_VECTORS` it writes them first. The cases at leaf
    /// zero are written with the counters of their tables, and the ones at the other leaves
    /// with the counters it finds.
    function checkCommitted(LeanXmssVectors.FixedLeaf memory fixedAt) internal {
        bool write = vm.envOr("LEANXMSS_WRITE_VECTORS", false);
        bool search = write && fixedAt.leaf != 0;
        if (search) tries = type(uint32).max;
        Case[] memory cases =
            fixedCases(fixedAt, search ? new uint32[2][](FIXED_SEARCHED) : fixedCounters(fixedAt));
        string memory root = LeanXmssVectors.fixedDir(fixedAt);
        if (write) {
            vm.createDir(root, true);
            Vm.DirEntry[] memory old = vm.readDir(root);
            for (uint256 i; i < old.length; i++) {
                if (old[i].isDir) vm.removeDir(old[i].path, true);
            }
        }
        for (uint256 i; i < cases.length; i++) {
            string memory dir = LeanXmssVectors.fixedCaseDir(fixedAt, cases[i].name);
            string memory file = string.concat(dir, "/data.yaml");
            if (write) {
                vm.createDir(dir, true);
                vm.writeFile(file, yaml(cases[i]));
            }
            assertTrue(vm.exists(file), string.concat(file, " is missing"));
            assertTrue(
                LeanXmssVectors.eq(vm.readFile(file), yaml(cases[i])),
                string.concat(file, " isn't the case built here")
            );
        }
        Vm.DirEntry[] memory entries = vm.readDir(root);
        uint256 dirs;
        for (uint256 i; i < entries.length; i++) {
            if (entries[i].isDir) dirs++;
        }
        assertEq(dirs, cases.length, "a directory isn't a case");
    }

    /// Prints `validCounters`, `leafZeroCounters`, `lastChainsCounters` and `closeCounters`, after
    /// a change to how the signatures are built, and fails if the signatures it printed leave an
    /// arm out. It takes four minutes and about 55B gas, which is more than a test has:
    ///   LEANXMSS_COUNTERS=true FOUNDRY_GAS_LIMIT=100000000000 \
    ///     forge test --match-test test_PrintCounters -vv
    /// After pasting the counters, write the fixed cases again, at the three leaves.
    function test_PrintCounters() public {
        vm.skip(!vm.envOr("LEANXMSS_COUNTERS", false));
        tries = type(uint32).max;
        uint32[16] memory indices = leaves();
        Wanted memory plain;
        bool[4][58][2] memory taken;
        for (uint256 i; i < VALID; i++) {
            (uint32[2] memory used,,,, uint256[2] memory digests) =
                signatureAt(indices[i % indices.length], i, [uint32(0), 0], plain);
            emit log_string(row("valid", used));
            take(taken, digests);
        }
        assertEveryArm(taken);
        bool[4][58][2] memory takenAtZero;
        for (uint256 i; i < FIXED_VALID; i++) {
            (uint32[2] memory used,,,, uint256[2] memory digests) = validAt(0, i, [uint32(0), 0]);
            emit log_string(row("leaf zero", used));
            take(takenAtZero, digests);
        }
        assertEveryLoopArm(takenAtZero);
        bool[4][58][2] memory takenLast;
        for (uint256 i; i < LAST_CHAINS; i++) {
            (uint32[2] memory used,,,, uint256[2] memory digests) =
                lastChainsAt(0, i, [uint32(0), 0]);
            emit log_string(row("last chains", used));
            take(takenLast, digests);
        }
        assertLastChains(takenLast);
        for (uint256 i; i < CLOSE; i++) {
            (uint32[2] memory used,,,) = checkClose(closeCase(0, i), i, [uint32(0), 0]);
            emit log_string(row("close", used));
        }
    }
}
