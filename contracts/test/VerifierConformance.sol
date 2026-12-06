// SPDX-License-Identifier: MIT
pragma solidity 0.8.38;

import {Test} from "forge-std/Test.sol";
import {Vm} from "forge-std/Vm.sol";
import {LeanXmssBuilder} from "./helpers/LeanXmssBuilder.sol";
import {LeanXmssReferenceHarness} from "./helpers/LeanXmssHarnesses.sol";
import {LeanXmssSuites} from "./helpers/LeanXmssSuites.sol";
import {LeanXmssVectors} from "./helpers/LeanXmssVectors.sol";

/// What every verifier of leanXMSS has to pass. The verifier under test is the one behind
/// `verifies`, and each verifier has a contract that runs these tests on it:
/// `VerifierWithLoopsTest`, `UnrolledVerifierTest`, and for the three builds of the verifier of
/// sys-asm `SysAsmWrapperTest`, `SysAsmBuilderOffsetsTest` and `SysAsmValidatorOffsetsTest`.
///
/// The tests of this contract run on every verifier as they are: the committed cases, one test
/// per suite, the digits that those cases take, and the sizes of a signature. The functions
/// whose name starts with `check` are tests that each contract declares for its verifier. They
/// differ in how much a verifier can run: the one with loops takes about 740k gas for a
/// signature, and the unrolled one about 14k. And forge only reads a `forge-config` line where
/// a test is declared.
///
/// A signature that a test builds has no secret key behind it. Its key gets the root that the
/// verifier with loops reaches, so for that verifier those tests only say something about what
/// it rejects.
abstract contract VerifierConformance is Test {
    uint256 internal constant SIGNATURE_LENGTH = LeanXmssBuilder.SIGNATURE_LENGTH;
    /// The parts of 16 bytes that a signature has after its index: the randomizer, the 64 chain
    /// values and the 32 siblings.
    uint256 internal constant PARTS = 97;
    /// The bits of a key, a message and a signature.
    uint256 internal constant BITS = 8 * (64 + SIGNATURE_LENGTH);

    /// The verifier with loops, which gives the root that a signature reaches.
    LeanXmssReferenceHarness internal loops;

    /// The paths of the cases that verify, from `vectors/`.
    string[] internal validPaths;

    /// The cases that a table test over `validCase` runs on, as places in `validPaths`: the
    /// three of `fixtureBase` by default, and every case that verifies with
    /// `FOUNDRY_PROFILE=deep`. Forge runs such a test once for each, with the gas of a test each
    /// time.
    uint256[] public fixtureValidCase;
    /// The cases of the `valid` suite at the three leaves of `LeanXmssSuites.bases`.
    uint256[] public fixtureBase;

    function setUp() public virtual {
        loops = new LeanXmssReferenceHarness();
        LeanXmssSuites.Case[] memory cases = LeanXmssSuites.all();
        for (uint256 i; i < cases.length; i++) {
            if (cases[i].fails != 0) continue;
            string memory path = LeanXmssSuites.path(cases[i]);
            for (uint256 b; b < 3; b++) {
                if (LeanXmssVectors.eq(path, basePath(b))) fixtureBase.push(validPaths.length);
            }
            if (deep()) fixtureValidCase.push(validPaths.length);
            validPaths.push(path);
        }
        assertEq(validPaths.length, LeanXmssSuites.VALID);
        assertEq(fixtureBase.length, 3);
        if (!deep()) fixtureValidCase = fixtureBase;
    }

    /// The path of the case of the `valid` suite at leaf `b` of `LeanXmssSuites.bases`.
    function basePath(uint256 b) internal pure returns (string memory) {
        return string.concat("verify/valid/", LeanXmssSuites.leafName(LeanXmssSuites.bases()[b]));
    }

    /// Whether the tests run with `FOUNDRY_PROFILE=deep`, which is for a long run.
    function deep() internal view returns (bool) {
        return LeanXmssVectors.eq(vm.envOr("FOUNDRY_PROFILE", string("default")), "deep");
    }

    // --- The verifier under test -------------------------------------------------------------

    /// Whether the verifier under test accepts the signature.
    function verifies(bytes32 key, bytes32 message, bytes memory signature)
        internal
        view
        virtual
        returns (bool);

    /// Checks a case whose key or message isn't 32 bytes, which the spec answers null for. A
    /// verifier whose arguments are 32 bytes can't be given one, so this does nothing unless a
    /// contract says what its verifier does with those bytes.
    function checkOtherSizes(bytes memory key, bytes memory message, bytes memory signature)
        internal
        view
        virtual {}

    /// Checks that the verifier under test gives the output of a committed case, whose key and
    /// message are 32 bytes.
    function checkCase(LeanXmssSuites.Case memory listed, LeanXmssVectors.VerifyCase memory c)
        internal
        view
        virtual
    {
        bool accepted = verifies(bytes32(c.publicKey), bytes32(c.message), c.signature);
        assertEq(accepted, listed.fails == 0, listed.name);
    }

    // --- The committed cases -----------------------------------------------------------------

    function test_LeanVmCases() public view {
        assertEq(replay(LeanXmssSuites.leanVm()), 0);
    }

    function test_ValidCases() public view {
        assertEq(replay(LeanXmssSuites.valid()), 0);
    }

    function test_LeafIndexCases() public view {
        assertEq(replay(LeanXmssSuites.leafIndex()), 0);
    }

    function test_CodewordCases() public view {
        assertEq(replay(LeanXmssSuites.codeword()), 0);
    }

    function test_TamperedCases() public view {
        assertEq(replay(LeanXmssSuites.tampered()), 0);
    }

    function test_TransplantCases() public view {
        assertEq(replay(LeanXmssSuites.transplant()), 0);
    }

    function test_RootCases() public view {
        assertEq(replay(LeanXmssSuites.root()), 0);
    }

    /// The four cases with a key or a message of 31 or 33 bytes are the only ones of another
    /// size.
    function test_LengthCases() public view {
        assertEq(replay(LeanXmssSuites.length()), 4);
    }

    function test_DegenerateCases() public view {
        assertEq(replay(LeanXmssSuites.degenerate()), 0);
    }

    function test_FullKeyCases() public view {
        assertEq(replay(LeanXmssSuites.fullKey()), 0);
    }

    /// Runs the verifier under test on the cases of a suite, which `LeanXmssSuites` names, and
    /// checks that it gives the output of each one. Returns how many of them have a key or a
    /// message that isn't 32 bytes.
    function replay(LeanXmssSuites.Case[] memory cases) internal view returns (uint256 otherSizes) {
        for (uint256 i; i < cases.length; i++) {
            if (!this.replayCase(cases[i])) otherSizes++;
        }
    }

    /// Runs the verifier under test on a case. The file of the case has to say the output that
    /// follows from the checks that `listed` says it fails, and its signature has to be at the
    /// leaf that `listed` has, which is the one in the name of the case. Returns whether the key
    /// and the message are 32 bytes. It is a call of its own, so that a test doesn't keep the
    /// memory of every case.
    function replayCase(LeanXmssSuites.Case calldata listed) external view returns (bool) {
        LeanXmssVectors.VerifyCase memory c = LeanXmssVectors.load(LeanXmssSuites.path(listed));
        assertEq(uint8(c.output), uint8(LeanXmssSuites.output(listed)), listed.name);
        if (listed.noLeaf) assertLt(c.signature.length, 4, listed.name);
        else assertEq(LeanXmssBuilder.leafOf(c.signature), listed.leaf, listed.name);
        if (c.publicKey.length != 32 || c.message.length != 32) {
            assertEq(listed.fails, LeanXmssSuites.SIZE, listed.name);
            checkOtherSizes(c.publicKey, c.message, c.signature);
            return false;
        }
        checkCase(listed, c);
        return true;
    }

    /// The cases that verify take each of the 64 chains at each of its four digits, twice: over
    /// the cases at leaf 0, where a proof of possession is, and over the cases at the other
    /// leaves. A chain is walked from its digit, and the unrolled verifier has code of its own
    /// for each chain, which branches on the digit. Its path has other code at leaf 0 too. So
    /// every branch of a verifier runs on a signature that it accepts.
    function test_ValidCasesTakeEveryArm() public view {
        bool[4][64][2] memory taken;
        uint256[2] memory cases;
        for (uint256 i; i < validPaths.length; i++) {
            (uint256 place, uint256[64] memory digits) = this.digitsOfValidCase(validPaths[i]);
            cases[place]++;
            for (uint256 chain; chain < 64; chain++) {
                taken[place][chain][digits[chain]] = true;
            }
        }
        for (uint256 place; place < 2; place++) {
            for (uint256 arm; arm < 256; arm++) {
                assertTrue(taken[place][arm / 4][arm % 4], vm.toString(256 * place + arm));
            }
        }
        assertEq(cases[0] + cases[1], LeanXmssSuites.VALID);
        assertGt(cases[0], 0);
    }

    /// The digits of the digest of a case, which the verifier under test has to accept. Returns
    /// 0 with them for a case at leaf 0, and 1 for one at another leaf.
    function digitsOfValidCase(string calldata path)
        external
        view
        returns (uint256 place, uint256[64] memory digits)
    {
        LeanXmssVectors.VerifyCase memory c = LeanXmssVectors.load(path);
        bytes32 key = bytes32(c.publicKey);
        assertTrue(verifies(key, bytes32(c.message), c.signature), path);
        uint32 leaf = LeanXmssBuilder.leafOf(c.signature);
        bytes16 digest = loops.messageDigest(
            LeanXmssBuilder.parameterOf(key),
            leaf,
            bytes32(c.message),
            LeanXmssBuilder.randomizerOf(c.signature)
        );
        return (leaf == 0 ? 0 : 1, loops.digits(digest));
    }

    // --- The size of a signature -------------------------------------------------------------

    /// A signature of any size from 0 to 1700 bytes but the right one is rejected. So is one
    /// with 256 bytes more and with 65,536 more, which a comparison of the low byte of the size,
    /// or of its two low bytes, takes for the right one.
    ///
    /// The signature is the valid one whose last sibling is zeros, followed by zeros. A verifier
    /// that doesn't look at the size reads zeros past the end of a short signature, so it
    /// accepts this one without its last bytes.
    function test_RejectsEveryOtherSize() public view {
        LeanXmssVectors.VerifyCase memory c =
            LeanXmssVectors.load("verify/valid/last_sibling_zeros");
        bytes32 key = bytes32(c.publicKey);
        bytes32 message = bytes32(c.message);
        bytes memory signature = bytes.concat(c.signature, new bytes(65536));
        for (uint256 size; size <= 1700; size++) {
            setLength(signature, size);
            if (verifies(key, message, signature) != (size == SIGNATURE_LENGTH)) {
                revert(string.concat("a signature of ", vm.toString(size), " bytes"));
            }
        }
        setLength(signature, SIGNATURE_LENGTH + 256);
        assertFalse(verifies(key, message, signature));
        setLength(signature, SIGNATURE_LENGTH + 65536);
        assertFalse(verifies(key, message, signature));
    }

    /// Sets the length of `data` to `size`, which is at most the length that it was made with.
    function setLength(bytes memory data, uint256 size) internal pure {
        assembly ("memory-safe") {
            mstore(data, size)
        }
    }

    // --- Changed bits and swapped parts ------------------------------------------------------

    /// One-bit changes of the key, the message and the signature of the valid case at `path`
    /// are rejected, and the case verifies again after them. With `every` they are all of the
    /// 12,960. Without it they are two for each part of 16 bytes and for the index: the low bit
    /// of its first byte and the high bit of its last one, which is 204 changes. Returns how
    /// many it made.
    ///
    /// Most bits leave the digest as it was, so the whole verification runs.
    function checkChangedBits(string memory path, bool every)
        internal
        view
        returns (uint256 changes)
    {
        LeanXmssVectors.VerifyCase memory c = LeanXmssVectors.load(path);
        bytes32 key = bytes32(c.publicKey);
        bytes32 message = bytes32(c.message);
        bytes memory signature = c.signature;
        assertTrue(verifies(key, message, signature), path);
        for (uint256 bit; bit < BITS; bit++) {
            if (!every && !atAnEndOfItsPart(bit)) continue;
            if (verifiesWithChangedBit(key, message, signature, bit)) {
                revert(string.concat(path, " verifies with bit ", vm.toString(bit), " changed"));
            }
            changes++;
        }
        assertTrue(verifies(key, message, signature), path);
    }

    /// Whether the verifier under test accepts a case with one bit changed: bit `bit % 8` of
    /// byte `bit / 8` of the key, the message and the signature in a row. It changes the
    /// signature in place and puts it back, since a copy for each bit would cost more than the
    /// verification.
    function verifiesWithChangedBit(
        bytes32 key,
        bytes32 message,
        bytes memory signature,
        uint256 bit
    ) internal view returns (bool accepted) {
        uint256 position = bit / 8;
        bytes1 flip = bytes1(uint8(1 << (bit % 8)));
        if (position < 32) {
            return verifies(key ^ (bytes32(flip) >> (8 * position)), message, signature);
        }
        if (position < 64) {
            return verifies(key, message ^ (bytes32(flip) >> (8 * (position - 32))), signature);
        }
        signature[position - 64] ^= flip;
        accepted = verifies(key, message, signature);
        signature[position - 64] ^= flip;
    }

    /// Whether a bit of a case is the low bit of the first byte of its part or the high bit of
    /// the last one. The parts are the two halves of the key, the two of the message, the index
    /// and the 97 parts of 16 bytes after it.
    function atAnEndOfItsPart(uint256 bit) internal pure returns (bool) {
        uint256 position = bit / 8;
        uint256 first = position < 64 ? position - position % 16 : 64;
        uint256 last = position < 64 ? first + 15 : 67;
        if (position >= 68) {
            first = position - (position - 68) % 16;
            last = first + 15;
        }
        return (position == first && bit % 8 == 0) || (position == last && bit % 8 == 7);
    }

    /// Two of the 97 parts of 16 bytes of the signature of the valid case at `path` swapped are
    /// rejected, unless the two are equal. With `every` they are all of the 4,656 pairs, and
    /// without it the 96 pairs of parts next to each other. Returns how many it made.
    function checkSwappedParts(string memory path, bool every)
        internal
        view
        returns (uint256 swaps)
    {
        LeanXmssVectors.VerifyCase memory c = LeanXmssVectors.load(path);
        bytes32 key = bytes32(c.publicKey);
        bytes32 message = bytes32(c.message);
        bytes memory signature = c.signature;
        for (uint256 i; i < PARTS; i++) {
            for (uint256 j = i + 1; j < (every ? PARTS : i + 2) && j < PARTS; j++) {
                bool same = swap(signature, i, j);
                if (verifies(key, message, signature) != same) {
                    revert(string.concat(path, ": parts ", vm.toString(i), " and ", vm.toString(j)));
                }
                swap(signature, i, j);
                swaps++;
            }
        }
        assertTrue(verifies(key, message, signature), path);
    }

    /// Swaps parts `i` and `j` of a signature, and returns whether they are equal.
    function swap(bytes memory signature, uint256 i, uint256 j) internal pure returns (bool same) {
        same = true;
        for (uint256 k; k < 16; k++) {
            uint256 a = LeanXmssBuilder.RANDOMIZER + 16 * i + k;
            uint256 b = LeanXmssBuilder.RANDOMIZER + 16 * j + k;
            if (signature[a] != signature[b]) same = false;
            (signature[a], signature[b]) = (signature[b], signature[a]);
        }
    }

    // --- Signatures that a test builds -------------------------------------------------------

    /// A committed case that verifies gets other chain values and siblings, from `seed`. The
    /// digest hashes the parameter, the index, the message and the randomizer and nothing else,
    /// so it is the same codeword, and the signature verifies under the root that it now
    /// reaches. Then it gets other siblings again. Each time, the verifier under test rejects it
    /// under the root that it had, and with a changed bit.
    function checkNewSignatureFromAValidCase(uint256 which, bytes32 seed) internal view {
        LeanXmssVectors.VerifyCase memory c =
            LeanXmssVectors.load(validPaths[which % validPaths.length]);
        bytes32 key = bytes32(c.publicKey);
        bytes32 message = bytes32(c.message);
        bytes memory signature = c.signature;
        uint256[2] memory from = [LeanXmssBuilder.VALUES, LeanXmssBuilder.SIBLINGS];
        for (uint256 round; round < from.length; round++) {
            LeanXmssBuilder.fill(
                signature, from[round], SIGNATURE_LENGTH, keccak256(abi.encode(seed, round))
            );
            assertFalse(verifies(key, message, signature));
            key = keyReached(LeanXmssBuilder.parameterOf(key), message, signature, true);
            assertTrue(verifies(key, message, signature));
            checkAChangedBit(key, message, signature, keccak256(abi.encode(seed, round, "bit")));
        }
    }

    /// A signature at a leaf of one of the shapes of `leafOfRun`, with a parameter and a message
    /// of its own and the randomizer that a search finds for them. The verifier under test
    /// accepts it under the root that it reaches, and rejects it with a changed bit.
    function checkNewSignatureAtAnyLeaf(uint32 leaf, uint8 shape, bytes32 seed) internal view {
        leaf = leafOfRun(leaf, shape);
        bytes16 parameter = parameterOfRun(shape, seed);
        bytes32 message = keccak256(abi.encode(seed, "message"));
        bytes16 randomizer =
            LeanXmssBuilder.search(parameter, leaf, message, seed, LeanXmssBuilder.TARGET_SUM);
        bytes memory signature = LeanXmssBuilder.signatureAt(leaf, randomizer, seed);
        bytes32 key = keyReached(parameter, message, signature, true);
        assertTrue(verifies(key, message, signature));
        checkAChangedBit(key, message, signature, seed);
    }

    /// A signature whose digest isn't a codeword, under the key with the root that its chains
    /// reach, so only the codeword check rejects it. The digits of the digest sum to 132, to
    /// 134, which a search finds, or to what the first randomizer gives.
    function checkDigestThatIsNotACodeword(uint32 leaf, uint8 shape, uint8 kind, bytes32 seed)
        internal
        view
    {
        leaf = leafOfRun(leaf, shape);
        bytes16 parameter = parameterOfRun(shape, seed);
        bytes32 message = keccak256(abi.encode(seed, "message"));
        bytes16 randomizer = bytes16(seed);
        uint256 sum = [uint256(132), 134, 0][kind % 3];
        if (sum != 0) randomizer = LeanXmssBuilder.search(parameter, leaf, message, seed, sum);
        bytes memory signature = LeanXmssBuilder.signatureAt(leaf, randomizer, seed);
        uint256[64] memory digits =
            loops.digits(loops.messageDigest(parameter, leaf, message, randomizer));
        uint256 found;
        for (uint256 i; i < digits.length; i++) {
            found += digits[i];
        }
        // The first randomizer gives a codeword about once in 140,000 runs.
        vm.assume(found != LeanXmssBuilder.TARGET_SUM);
        if (sum != 0) assertEq(found, sum);
        bytes32 key = keyReached(parameter, message, signature, false);
        assertFalse(verifies(key, message, signature));
    }

    /// Random bytes are rejected, by the verifier under test and by the one with loops: a
    /// signature of any size up to 2000 bytes, one of the right size, and one of the right size
    /// at leaf 0.
    function checkRandomBytes(uint8 kind, bytes32 seed) internal view {
        uint256 size = SIGNATURE_LENGTH;
        if (kind % 3 == 0) size = uint256(keccak256(abi.encode(seed, "size"))) % 2001;
        bytes memory signature = new bytes(size);
        LeanXmssBuilder.fill(signature, 0, size, seed);
        if (kind % 3 == 2) {
            for (uint256 i; i < 4; i++) {
                signature[i] = 0;
            }
        }
        bytes32 key = keccak256(abi.encode(seed, "key"));
        bytes32 message = keccak256(abi.encode(seed, "message"));
        assertFalse(loops.verify(key, message, signature));
        assertFalse(verifies(key, message, signature));
    }

    /// The key with that parameter and the root that the signature reaches, which the verifier
    /// with loops gives. The digest of the signature has to be a codeword or not, as `codeword`
    /// says.
    function keyReached(bytes16 parameter, bytes32 message, bytes memory signature, bool codeword)
        internal
        view
        returns (bytes32)
    {
        (bool found, bytes16 reached) =
            loops.root(LeanXmssBuilder.keyOf(0, parameter), message, signature);
        assertEq(found, codeword);
        return LeanXmssBuilder.keyOf(reached, parameter);
    }

    /// The verifier under test rejects a case that verifies with one bit changed, which `seed`
    /// picks among the bits of the key, the message and the signature.
    function checkAChangedBit(bytes32 key, bytes32 message, bytes memory signature, bytes32 seed)
        internal
        view
    {
        uint256 bit = uint256(keccak256(abi.encode(seed, "changed bit"))) % BITS;
        assertFalse(verifiesWithChangedBit(key, message, signature, bit));
    }

    /// The leaf of a run, from a random one. One run in eight is at leaf 0, where a proof of
    /// possession is and the unrolled verifier has other code for the path. The other shapes are
    /// one bit set, one bit clear, a run of ones from the low end, few bits set, most bits set,
    /// and two in eight are any leaf.
    function leafOfRun(uint32 leaf, uint8 shape) internal pure returns (uint32) {
        uint256 kind = shape % 8;
        if (kind == 0) return 0;
        if (kind == 1) return uint32(1 << (leaf % 32));
        if (kind == 2) return ~uint32(1 << (leaf % 32));
        if (kind == 3) return uint32((uint256(1) << (1 + leaf % 32)) - 1);
        if (kind == 4) return leaf & ((leaf << 16) | (leaf >> 16));
        if (kind == 5) return leaf | ((leaf << 16) | (leaf >> 16));
        return leaf;
    }

    /// The parameter of a run, from its seed. Two runs in sixteen have one of zeros and one of
    /// `0xff`.
    function parameterOfRun(uint8 shape, bytes32 seed) internal pure returns (bytes16) {
        if (shape >> 4 == 0) return bytes16(0);
        if (shape >> 4 == 1) return bytes16(type(uint128).max);
        return bytes16(keccak256(abi.encode(seed, "parameter")));
    }

    // --- Windows of consecutive leaves --------------------------------------------------------

    /// The bytes of an input of a sweep: `key (32) ‖ message (32) ‖ signature (1556)`.
    uint256 internal constant SWEEP_INPUT = 64 + SIGNATURE_LENGTH;

    /// The verifier accepts a signature at each leaf of windows of consecutive leaves, which
    /// leanVM signed, each window under one key. The generator in `xmss/` writes the signatures,
    /// which aren't committed, and a window takes more gas than a test has. So the test only
    /// runs when `LEANXMSS_SWEEP` has the directory of the windows, from `contracts/`. A script
    /// signs the windows and runs the test:
    ///   ./scripts/sweep.sh [--from <leaf> --count <n>] [--key <name>]
    ///
    /// A window is a directory with the files `0.bin`, `1.bin` and so on, with the inputs one
    /// after another. Its first leaf is the one of its first signature, and every signature
    /// after it has to be at the next leaf, under the same key.
    function test_Sweep() public {
        string memory dir = vm.envOr("LEANXMSS_SWEEP", string(""));
        vm.skip(bytes(dir).length == 0);
        Vm.DirEntry[] memory windows = vm.readDir(dir);
        assertGt(windows.length, 0, "no windows");
        Swept memory all;
        all.leastGas = type(uint256).max;
        for (uint256 w; w < windows.length; w++) {
            assertTrue(windows[w].isDir, windows[w].path);
            Swept memory window = sweepWindow(windows[w].path);
            all.signatures += window.signatures;
            if (window.leastGas < all.leastGas) all.leastGas = window.leastGas;
            if (window.mostGas > all.mostGas) all.mostGas = window.mostGas;
        }
        emit log_named_uint("windows", windows.length);
        emit log_named_uint("signatures", all.signatures);
        emit log_named_uint("least gas of a verification", all.leastGas);
        emit log_named_uint("most gas of a verification", all.mostGas);
    }

    /// What a sweep ran: how many signatures, the leaf of the first one and their key, and the
    /// least and the most gas that the frame of the verifier took for one.
    struct Swept {
        uint256 signatures;
        uint256 first;
        bytes32 key;
        uint256 leastGas;
        uint256 mostGas;
    }

    /// Runs the signatures of a window.
    function sweepWindow(string memory dir) internal returns (Swept memory window) {
        window.leastGas = type(uint256).max;
        for (uint256 file; vm.exists(sweepFile(dir, file)); file++) {
            Swept memory part = this.runSweepFile(sweepFile(dir, file));
            if (file == 0) (window.first, window.key) = (part.first, part.key);
            assertEq(
                part.first, window.first + window.signatures, "the leaves are one after another"
            );
            assertEq(part.key, window.key, "one key signs the window");
            window.signatures += part.signatures;
            if (part.leastGas < window.leastGas) window.leastGas = part.leastGas;
            if (part.mostGas > window.mostGas) window.mostGas = part.mostGas;
        }
        assertGt(window.signatures, 0, "no signatures");
        emit log_named_string(
            "leaves",
            string.concat(
                vm.toString(abi.encodePacked(uint32(window.first))),
                " to ",
                vm.toString(abi.encodePacked(uint32(window.first + window.signatures - 1)))
            )
        );
    }

    function sweepFile(string memory dir, uint256 file) internal pure returns (string memory) {
        return string.concat(dir, "/", vm.toString(file), ".bin");
    }

    /// Runs the inputs of a file of a sweep. It reads the file in a call of its own, so that
    /// the test doesn't keep the memory of every file.
    function runSweepFile(string memory path) external view returns (Swept memory) {
        return this.runSweepInputs(vm.readFileBinary(path));
    }

    /// Runs inputs that are one after another.
    function runSweepInputs(bytes calldata inputs) external view returns (Swept memory part) {
        assertGt(inputs.length, 0);
        assertEq(inputs.length % SWEEP_INPUT, 0);
        part.signatures = inputs.length / SWEEP_INPUT;
        part.key = bytes32(inputs[:32]);
        part.first = LeanXmssBuilder.leafOf(inputs[64:68]);
        part.leastGas = type(uint256).max;
        for (uint256 i; i < part.signatures; i++) {
            bytes calldata input = inputs[i * SWEEP_INPUT:(i + 1) * SWEEP_INPUT];
            assertEq(bytes32(input[:32]), part.key);
            assertEq(LeanXmssBuilder.leafOf(input[64:68]), part.first + i);
            assertTrue(verifies(part.key, bytes32(input[32:64]), input[64:]));
            // The frame of the verifier is the last call that `verifies` made.
            uint256 gas = vm.lastFrameGas().gasTotalUsed;
            if (gas < part.leastGas) part.leastGas = gas;
            if (gas > part.mostGas) part.mostGas = gas;
        }
    }
}

/// The interface of the two verifiers in Solidity, behind their harnesses.
interface SolidityVerifier {
    function verify(bytes32 publicKey, bytes32 message, bytes calldata signature)
        external
        view
        returns (bool);
}

/// What a verifier in Solidity has to pass besides: its signature is an argument of dynamic size
/// in the calldata, so the tests put it at other places there.
abstract contract SolidityVerifierConformance is VerifierConformance {
    /// The verifier under test, behind `verify(bytes32, bytes32, bytes)`.
    address internal verifier;

    function verifies(bytes32 key, bytes32 message, bytes memory signature)
        internal
        view
        virtual
        override
        returns (bool)
    {
        return SolidityVerifier(verifier).verify(key, message, signature);
    }

    /// The answer doesn't depend on where the signature is in the calldata. It is the same
    /// after 0 to 40 bytes of `0xff`, so at offsets that aren't a multiple of 32, and with the
    /// signature ending where the calldata ends, with no padding, or followed by `0xff`. The
    /// cases are one that verifies and one that only the root rejects.
    function test_TheAnswerDoesNotDependOnThePlaceInTheCalldata() public view {
        string[2] memory paths =
            ["verify/valid/leaf_ffffffff", "leanvm/xmss/verify/verify_reject_last_path_node"];
        bytes memory ones = filler(100);
        for (uint256 p; p < paths.length; p++) {
            LeanXmssVectors.VerifyCase memory c = LeanXmssVectors.load(paths[p]);
            bool expected = c.output == LeanXmssVectors.Output.True;
            for (uint256 pad; pad <= 40; pad++) {
                assertEq(verifiesAt(c, SIGNATURE_LENGTH, pad, ""), expected, paths[p]);
                assertEq(verifiesAt(c, SIGNATURE_LENGTH, pad, ones), expected, paths[p]);
            }
        }
    }

    /// A signature of 1555 bytes is rejected when the byte that it lacks is in the calldata
    /// right after it, and one of 1557 bytes whatever its last byte is. A verifier that reads
    /// the bytes without looking at the size accepts both.
    function test_RejectsAnotherSizeWhateverFollowsInTheCalldata() public view {
        LeanXmssVectors.VerifyCase memory c = LeanXmssVectors.load("verify/valid/leaf_ffffffff");
        for (uint256 pad; pad < 33; pad += 16) {
            assertTrue(verifiesAt(c, SIGNATURE_LENGTH, pad, ""));
            assertFalse(verifiesAt(c, SIGNATURE_LENGTH - 1, pad, ""));
            assertFalse(verifiesAt(c, SIGNATURE_LENGTH - 1, pad, filler(64)));
            assertFalse(verifiesAt(c, SIGNATURE_LENGTH + 1, pad, hex"00"));
            assertFalse(verifiesAt(c, SIGNATURE_LENGTH + 1, pad, filler(64)));
        }
    }

    /// Whether the verifier accepts a case whose signature is in the calldata after `pad` bytes
    /// of `0xff`, with `size` as its length, and `tail` after its bytes.
    function verifiesAt(
        LeanXmssVectors.VerifyCase memory c,
        uint256 size,
        uint256 pad,
        bytes memory tail
    ) internal view returns (bool) {
        bytes memory data = abi.encodePacked(
            SolidityVerifier.verify.selector,
            c.publicKey,
            c.message,
            uint256(0x60 + pad),
            filler(pad),
            size,
            c.signature,
            tail
        );
        (bool ok, bytes memory answer) = verifier.staticcall(data);
        assertTrue(ok);
        return abi.decode(answer, (bool));
    }

    /// `size` bytes of `0xff`.
    function filler(uint256 size) internal pure returns (bytes memory ones) {
        ones = new bytes(size);
        for (uint256 i; i < size; i++) {
            ones[i] = 0xff;
        }
    }
}
