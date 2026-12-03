// SPDX-License-Identifier: MIT
pragma solidity 0.8.38;

import {Vm} from "forge-std/Vm.sol";
import {AgainstReference} from "./LeanXmssReference.t.sol";
import {LeanXmssSysAsmModel} from "./helpers/LeanXmssSysAsmModel.sol";
import {LeanXmssVectors} from "./helpers/LeanXmssVectors.sol";

/// The model of the verifier of sys-asm, which takes its signature from calldata.
contract LeanXmssSysAsmModelHarness {
    function verify(uint32 mask, bytes32 publicKey, bytes32 message, bytes calldata signature)
        external
        pure
        returns (bool)
    {
        return LeanXmssSysAsmModel.verify(mask, publicKey, message, signature);
    }

    function roots(bytes32 publicKey, bytes32 message, bytes calldata signature)
        external
        pure
        returns (bool, bytes16, bool, bytes16)
    {
        return LeanXmssSysAsmModel.roots(publicKey, message, signature);
    }
}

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
///
/// The verifier checks that the leaf is reserved before anything else, with a mask over the four
/// index bytes. Past the first bottom tree it doesn't follow the spec, so there the tests above
/// can't tell whether the mask rejects a signature or the rest of the code does. The tests at
/// the end of this contract build signatures that only the mask rejects, and run them on the
/// wrapper with other masks.
contract LeanXmssWrapperTest is AgainstReference {
    address internal constant WRAPPER = address(uint160(uint256(keccak256("leanxmss_test"))));
    /// The wrapper that `scripts/copy-wrapper.sh` assembles with the mask of `twoByteMask`.
    address internal constant TWO_BYTE_MASK =
        address(uint160(uint256(keccak256("leanxmss_test_two_byte_mask"))));
    /// Where a test puts the wrapper with the mask it needs.
    address internal constant OTHER_MASK =
        address(uint160(uint256(keccak256("leanxmss_test with another mask"))));

    string internal constant SYS_ASM = "test/vectors/sys-asm/";
    /// The signatures at every reserved leaf, which aren't committed.
    string internal constant EVERY_LEAF = "test/vectors/every_reserved_leaf/";
    /// How many signatures a file of `EVERY_LEAF` has, which is `FILE_LEAVES` in the generator.
    uint256 internal constant EVERY_LEAF_FILE = 256;
    uint256 internal constant INPUT_LENGTH = 64 + SIGNATURE_LENGTH;
    /// How many cases `indexCheckCase` has: one for each bit of the last two index bytes.
    uint256 internal constant INDEX_CHECK = 16;

    LeanXmssSysAsmModelHarness internal model;

    function setUp() public override {
        super.setUp();
        vm.etch(WRAPPER, code("leanxmss_test"));
        vm.etch(TWO_BYTE_MASK, code("leanxmss_test_two_byte_mask"));
        model = new LeanXmssSysAsmModelHarness();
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
    /// accepts the ones at a reserved leaf and no other. The wrapper with the mask of two bytes
    /// gives the same answers: past the first bottom tree it rejects what the wrapper rejects,
    /// since the code after the mask doesn't follow the spec there.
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
            assertEq(accepts(TWO_BYTE_MASK, input), leaf < reservedLeaves, c.name);
            if (leaf < reservedLeaves) accepted++;
            if (leaf >> 16 != 0) pastTheFirstTree++;
        }
        // There are cases at reserved leaves, in the first bottom tree past them, and past that
        // tree. `LeanXmssTest` checks the leaf of each one.
        assertGt(accepted, 0);
        assertGt(cases.length, accepted + pastTheFirstTree);
        assertEq(pastTheFirstTree, 16);
    }

    /// The wrapper accepts the signatures of `leafPowersOfTwo` in `leanxmss_pop.json`: the
    /// message of the first proof of possession, signed at each reserved leaf `2^k`. The
    /// registration contracts of sys-asm accept a proof only at leaf 0, and these signatures
    /// test their check of the leaf, bit by bit. That needs the verifier to accept each one.
    function test_AcceptsTheLeafPowersOfTwo() public view {
        string memory pop = vm.readFile(LeanXmssVectors.POP);
        for (uint256 k; uint256(1) << k < reservedLeaves; k++) {
            string memory at = string.concat(".leafPowersOfTwo[", vm.toString(k), "]");
            bytes memory sig = vm.parseJsonBytes(pop, string.concat(at, ".signature"));
            assertEq(leafOf(sig), 1 << k);
            bytes memory input = bytes.concat(
                vm.parseJsonBytes32(pop, string.concat(at, ".xmssPubkey")),
                vm.parseJsonBytes32(pop, string.concat(at, ".message")),
                sig
            );
            assertTrue(accepts(WRAPPER, input));
        }
    }

    // --- The check of the leaf index ---------------------------------------------------------

    /// The mask of the wrapper, `not_reserved` in sys-asm: the bits that the index of a reserved
    /// leaf doesn't have, over the four index bytes read as a big-endian number.
    function reservedMask() internal view returns (uint32) {
        return swap32(~(reservedLeaves - 1));
    }

    /// That mask without the bits of the last two index bytes, which are the low half of the
    /// number. A wrapper with it accepts a signature past the first bottom tree, when the rest
    /// of its code does.
    function twoByteMask() internal view returns (uint32) {
        return reservedMask() & 0xffff0000;
    }

    /// The bit of the mask for bit `k` of the leaf index.
    function maskBit(uint256 k) internal pure returns (uint32) {
        return swap32(uint32(1) << uint32(k));
    }

    function swap32(uint32 x) internal pure returns (uint32) {
        return (x >> 24) | ((x >> 8) & 0xff00) | ((x << 8) & 0xff0000) | (x << 24);
    }

    /// The code of the wrapper with another mask. The wrapper pushes its mask once, as the
    /// operand of a PUSH of the mask's size, and the operand is replaced.
    function codeWithMask(uint32 mask) internal view returns (bytes memory wrapper) {
        wrapper = code("leanxmss_test");
        uint32 old = reservedMask();
        uint256 size = old >> 24 != 0 ? 4 : old >> 16 != 0 ? 3 : old >> 8 != 0 ? 2 : 1;
        assertEq(mask >> (8 * size), 0);
        bytes memory push = new bytes(1 + size);
        push[0] = bytes1(uint8(0x5f + size));
        for (uint256 b; b < size; b++) {
            push[1 + b] = bytes1(uint8(old >> (8 * (size - 1 - b))));
        }
        uint256[] memory found = occurrences(wrapper, push);
        assertEq(found.length, 1, "the wrapper doesn't push its mask once");
        for (uint256 b; b < size; b++) {
            wrapper[found[0] + 1 + b] = bytes1(uint8(mask >> (8 * (size - 1 - b))));
        }
    }

    /// Where `part` is in `whole`.
    function occurrences(bytes memory whole, bytes memory part)
        internal
        pure
        returns (uint256[] memory found)
    {
        found = new uint256[](whole.length);
        uint256 n;
        for (uint256 i; i + part.length <= whole.length; i++) {
            bool same = true;
            for (uint256 b; b < part.length && same; b++) {
                same = whole[i + b] == part[b];
            }
            if (same) found[n++] = i;
        }
        assembly {
            mstore(found, n)
        }
    }

    /// The wrapper that sys-asm's assembler gives for the mask of two bytes is the wrapper with
    /// that mask in place of its own, and nothing else changed. So the tests below run the code
    /// of the wrapper, and `codeWithMask` changes the mask and only the mask.
    function test_TheTwoByteMaskWrapperOnlyHasAnotherMask() public view {
        assertEq(codeWithMask(twoByteMask()), code("leanxmss_test_two_byte_mask"));
        assertEq(codeWithMask(reservedMask()), code("leanxmss_test"));
        assertTrue(twoByteMask() != reservedMask());
    }

    /// A signature at `leaf` that the code of sys-asm accepts when its mask lets the leaf
    /// through, built as `signatureAt` builds one that the spec accepts. The digests and the
    /// roots are the ones of `LeanXmssSysAsmModel`: the top layer signs the root that the code
    /// reaches in the bottom one, with the key of index zero.
    function modelSignatureAt(uint32 leaf, uint256 salt, uint32[2] memory counters)
        internal
        view
        returns (uint32[2] memory used, bytes32 key, bytes32 message, bytes memory sig)
    {
        sig = new bytes(SIGNATURE_LENGTH);
        fill(sig, 0, SIGNATURE_LENGTH, bytes32(salt));
        writeIndex(sig, leaf);
        key = keccak256(abi.encode(salt, "key"));
        message = keccak256(abi.encode(salt, "message"));
        bytes32[2] memory high = highBytes(salt);

        (used[0],) = find(digestOf(key, 0, leaf, message, 32, high[0]), counters[0]);
        if (used[0] == 0) return (used, key, message, sig);
        write16(sig, 4, randomizer(high[0], used[0]));
        (bool bottomValid, bytes16 bottom,,) = model.roots(key, message, sig);
        assertTrue(bottomValid);
        (used[1],) = find(digestOf(key, 1, 0, bottom, 16, high[1]), counters[1]);
        if (used[1] == 0) return (used, key, message, sig);
        write16(sig, TOP_LAYER, randomizer(high[1], used[1]));
        (,, bool topValid, bytes16 top) = model.roots(key, message, sig);
        assertTrue(topValid);
        key = bytes32(top) | (key & LOW_HALF);
    }

    /// Case `k` of the index check, which is at the leaf with only bit `16 + k` of its index
    /// set. The verifier of sys-asm would accept its signature without the bit of the mask for
    /// that bit of the index, so the mask is all that rejects it. Its output is false: the
    /// signature doesn't verify, since past the first bottom tree the code after the mask
    /// doesn't follow the spec.
    function indexCheckCase(uint256 k, uint32[2] memory counters)
        internal
        view
        returns (uint32[2] memory used, Case memory c)
    {
        uint32 leaf = uint32(1) << uint32(16 + k);
        uint256 salt = uint256(keccak256(abi.encode("index check", leaf)));
        c.name = string.concat("bit_", vm.toString(16 + k));
        (used, c.key, c.message, c.signature) = modelSignatureAt(leaf, salt, counters);
    }

    /// The directory of case `k` of the index check.
    function indexCheckDir(uint256 k) internal pure returns (string memory) {
        return
            string.concat(
                LeanXmssVectors.INDEX_CHECK, "/verify_index_check_bit_", vm.toString(16 + k)
            );
    }

    /// Only the mask rejects each case of the index check. The two Solidity verifiers reject
    /// it, as leanVM does, and so does the wrapper. The wrapper with the mask of two bytes
    /// accepts it. So does the wrapper whose mask only lacks the bit of the case, and the
    /// wrapper whose mask lacks any other single bit rejects it, so each bit of the last two
    /// index bytes has a case that fails if the mask doesn't have it.
    function test_OnlyTheMaskRejectsTheIndexCheckCases() public {
        bytes[] memory inputs = new bytes[](INDEX_CHECK);
        for (uint256 k; k < INDEX_CHECK; k++) {
            LeanXmssVectors.VerifyCase memory file = LeanXmssVectors.loadCase(indexCheckDir(k));
            (, Case memory c) = indexCheckCase(k, countersOf(file.signature));
            inputs[k] = bytes.concat(c.key, c.message, c.signature);
            assertEq(leafOf(c.signature), 1 << (16 + k), c.name);

            assertFalse(referenceHarness.verify(c.key, c.message, c.signature), c.name);
            assertFalse(accepts(WRAPPER, inputs[k]), c.name);
            assertFalse(model.verify(reservedMask(), c.key, c.message, c.signature), c.name);

            assertTrue(accepts(TWO_BYTE_MASK, inputs[k]), c.name);
            assertTrue(model.verify(twoByteMask(), c.key, c.message, c.signature), c.name);
        }
        for (uint256 bit = 16; bit < 32; bit++) {
            vm.etch(OTHER_MASK, codeWithMask(reservedMask() & ~maskBit(bit)));
            for (uint256 k; k < INDEX_CHECK; k++) {
                assertEq(accepts(OTHER_MASK, inputs[k]), bit == 16 + k);
            }
        }
    }

    /// The cases of the index check are the files of `test/vectors/index_check/verify`, which
    /// sys-asm copies. Their randomizers are in the files and nowhere else, so writing the files
    /// searches for them, which takes about 5B gas, more than a test has:
    ///   LEANXMSS_WRITE_VECTORS=true FOUNDRY_GAS_LIMIT=200000000000 \
    ///     forge test --match-test CasesAreCommitted
    function test_IndexCheckCasesAreCommitted() public {
        bool write = vm.envOr("LEANXMSS_WRITE_VECTORS", false);
        if (write) {
            tries = type(uint32).max;
            vm.createDir(LeanXmssVectors.INDEX_CHECK, true);
            Vm.DirEntry[] memory old = vm.readDir(LeanXmssVectors.INDEX_CHECK);
            for (uint256 i; i < old.length; i++) {
                if (old[i].isDir) vm.removeDir(old[i].path, true);
            }
        }
        for (uint256 k; k < INDEX_CHECK; k++) {
            string memory file = string.concat(indexCheckDir(k), "/data.yaml");
            uint32[2] memory counters;
            if (!write) {
                assertTrue(vm.exists(file), string.concat(file, " is missing"));
                counters = countersOf(LeanXmssVectors.loadCase(indexCheckDir(k)).signature);
            }
            (uint32[2] memory used, Case memory c) = indexCheckCase(k, counters);
            assertTrue(used[1] != 0);
            if (write) {
                vm.createDir(indexCheckDir(k), true);
                vm.writeFile(file, yaml(c));
            }
            assertTrue(
                LeanXmssVectors.eq(vm.readFile(file), yaml(c)),
                string.concat(file, " isn't the case built here")
            );
        }
        Vm.DirEntry[] memory entries = vm.readDir(LeanXmssVectors.INDEX_CHECK);
        uint256 dirs;
        for (uint256 i; i < entries.length; i++) {
            if (entries[i].isDir) dirs++;
        }
        assertEq(dirs, INDEX_CHECK, "a directory isn't a case");
    }

    /// The same as the cases of the index check at a random leaf past the first bottom tree,
    /// with any bits in its last two index bytes and a reserved leaf in the first two. The
    /// bottom path then has nodes on both sides, under addresses that keep the last two bytes.
    /// The wrapper with the mask of two bytes accepts the signature, and the wrapper and the
    /// reference reject it.
    ///
    /// forge-config: default.fuzz.runs = 2
    /// forge-config: deep.fuzz.runs = 250
    function testFuzz_OnlyTheMaskRejectsPastTheFirstTree(uint32 leaf, uint256 salt) public view {
        if (leaf >> 16 == 0) leaf |= uint32(1) << uint32(16 + salt % 16);
        leaf = (leaf & 0xffff0000) | ((leaf & 0xffff) % reservedLeaves);
        (uint32[2] memory used, bytes32 key, bytes32 message, bytes memory sig) =
            modelSignatureAt(leaf, salt, [uint32(0), 0]);
        vm.assume(used[1] != 0);
        bytes memory input = bytes.concat(key, message, sig);
        assertTrue(accepts(TWO_BYTE_MASK, input));
        assertTrue(model.verify(twoByteMask(), key, message, sig));
        assertFalse(accepts(WRAPPER, input));
        assertFalse(model.verify(reservedMask(), key, message, sig));
        assertFalse(referenceHarness.verify(key, message, sig));
    }

    // --- Every reserved leaf -----------------------------------------------------------------

    /// The wrapper and the reference accept a signature at every reserved leaf of one key, which
    /// leanVM signed. The generator in `xmss/` writes the signatures, about 80 MB that aren't
    /// committed, and the test takes about 4B gas, more than a test has. A script signs them
    /// and runs the test, under the default key or under the key of a name:
    ///   ./scripts/every-reserved-leaf.sh [--key <name>] [--part <i>/<n>]
    /// It prints the lowest and the highest gas that the wrapper executes in, and their leaves.
    ///
    /// With a part, the generator only signs the `i`-th of `n` parts of the leaves, and
    /// `LEANXMSS_EVERY_LEAF_PART=<i>/<n>` makes the test run that part. All the parts of an `n`
    /// run every reserved leaf, each on a machine of its own.
    function test_EveryReservedLeaf() public {
        vm.skip(!vm.envOr("LEANXMSS_EVERY_LEAF", false));
        (uint256 file, uint256 end) = everyLeafPart();
        uint256 first = file * EVERY_LEAF_FILE;
        uint256 last = end * EVERY_LEAF_FILE;
        if (last > reservedLeaves) last = reservedLeaves;
        uint256 leaves;
        uint256[2] memory low = [type(uint256).max, 0];
        uint256[2] memory high;
        for (; file < end; file++) {
            (uint256 count, uint256[2] memory lowest, uint256[2] memory highest) =
                this.runFile(file, first + leaves);
            leaves += count;
            if (lowest[0] < low[0]) low = lowest;
            if (highest[0] > high[0]) high = highest;
        }
        assertEq(leaves, last - first);
        emit log_named_uint("first leaf", first);
        emit log_named_uint("signatures", leaves);
        emit log_named_uint("lowest gas", low[0]);
        emit log_named_uint("at leaf", low[1]);
        emit log_named_uint("highest gas", high[0]);
        emit log_named_uint("at leaf", high[1]);
    }

    /// The files of the part that `LEANXMSS_EVERY_LEAF_PART` names, from `file` to the one
    /// before `end`. It names the `i`-th of `n` parts, from 1, as `<i>/<n>`. The parts are one
    /// after another and together have every file, as in the generator. Without it they are
    /// all the files.
    function everyLeafPart() internal view returns (uint256 file, uint256 end) {
        uint256[] memory whole = new uint256[](2);
        (whole[0], whole[1]) = (1, 1);
        uint256[] memory part = vm.envOr("LEANXMSS_EVERY_LEAF_PART", "/", whole);
        assertEq(part.length, 2);
        uint256 files = (reservedLeaves + EVERY_LEAF_FILE - 1) / EVERY_LEAF_FILE;
        assertTrue(1 <= part[0] && part[0] <= part[1] && part[1] <= files);
        return ((part[0] - 1) * files / part[1], part[0] * files / part[1]);
    }

    function everyLeafFile(uint256 file) internal pure returns (string memory) {
        return string.concat(EVERY_LEAF, vm.toString(file), ".bin");
    }

    /// Runs the inputs of a file of `test_EveryReservedLeaf`, which are at the leaves from
    /// `first` on. It reads the file in a call of its own, so that the test doesn't keep the
    /// memory of every file, which is more than a test has.
    function runFile(uint256 file, uint256 first)
        external
        view
        returns (uint256 count, uint256[2] memory lowest, uint256[2] memory highest)
    {
        return this.runInputs(vm.readFileBinary(everyLeafFile(file)), first);
    }

    /// Runs inputs that are one after another, at the leaves from `first` on. Returns how many
    /// they are, and the lowest and the highest gas that the wrapper executed in, each with its
    /// leaf.
    function runInputs(bytes calldata inputs, uint256 first)
        external
        view
        returns (uint256 count, uint256[2] memory lowest, uint256[2] memory highest)
    {
        assertEq(inputs.length % INPUT_LENGTH, 0);
        count = inputs.length / INPUT_LENGTH;
        lowest[0] = type(uint256).max;
        for (uint256 i; i < count; i++) {
            bytes calldata input = inputs[i * INPUT_LENGTH:(i + 1) * INPUT_LENGTH];
            uint256 leaf = first + i;
            assertEq(leafOf(input[64:68]), leaf);
            assertTrue(
                referenceHarness.verify(bytes32(input[:32]), bytes32(input[32:64]), input[64:])
            );
            (bool ok, bytes memory out) = WRAPPER.staticcall(input);
            uint256 gas = vm.lastFrameGas().gasTotalUsed;
            assertTrue(ok);
            assertEq(out, abi.encode(uint256(1)));
            if (gas < lowest[0]) lowest = [gas, leaf];
            if (gas > highest[0]) highest = [gas, leaf];
        }
    }
}
