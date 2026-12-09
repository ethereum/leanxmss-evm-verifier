// SPDX-License-Identifier: MIT
pragma solidity 0.8.38;

import {Test} from "forge-std/Test.sol";
import {Vm} from "forge-std/Vm.sol";
import {LeanXmssBuilder} from "./helpers/LeanXmssBuilder.sol";
import {LeanXmssReferenceHarness} from "./helpers/LeanXmssHarnesses.sol";
import {LeanXmssVectors} from "./helpers/LeanXmssVectors.sol";

/// What every verifier of leanXMSS has to pass. The verifier under test is the one behind
/// `verifies`, and each verifier has a contract that runs these tests on it:
/// `VerifierWithLoopsTest`, `UnrolledVerifierTest`, and for the three builds of the verifier of
/// sys-asm `SysAsmWrapperTest`, `SysAsmBuilderOffsetsTest` and `SysAsmValidatorOffsetsTest`.
///
/// The tests of this contract run on every verifier as they are: the committed cases, one test
/// per suite, and the sizes of a public key, a message and a signature. The functions whose name
/// starts with `check` are tests that each contract declares for its verifier. They differ in how
/// much a verifier can run: the one with loops takes about 250k gas for a signature, and the
/// unrolled one about 15k. And forge only reads a `forge-config` line where a test is declared.
///
/// A signature that a test builds has no secret key behind it. It starts from explicit chain
/// starts (`OneTimeKey`), folds the siblings to fix `root`, searches for a digest under that
/// `root`, and opens each chain at its digit.
abstract contract VerifierConformance is Test {
    uint256 internal constant KEY_LENGTH = LeanXmssBuilder.KEY_LENGTH;
    uint256 internal constant MESSAGE_LENGTH = LeanXmssBuilder.MESSAGE_LENGTH;
    uint256 internal constant SIGNATURE_LENGTH = LeanXmssBuilder.SIGNATURE_LENGTH;
    uint256 internal constant N = LeanXmssBuilder.N;
    /// The parts of 18 bytes that a signature has after its index: the randomizer, the 72 chain
    /// values and the 32 siblings.
    uint256 internal constant PARTS = 105;
    /// The bits of a key, a message and a signature.
    uint256 internal constant BITS = 8 * (KEY_LENGTH + MESSAGE_LENGTH + SIGNATURE_LENGTH);

    /// The verifier with loops, which gives the root that a signature reaches.
    LeanXmssReferenceHarness internal loops;

    /// The paths of the cases that verify, from `vectors/`.
    string[] internal validPaths;

    /// The cases that a table test over `validCase` runs on, as places in `validPaths`: the
    /// three of `fixtureBase` by default, and every case that verifies with
    /// `FOUNDRY_PROFILE=deep`. Forge runs such a test once for each, with the gas of a test each
    /// time.
    uint256[] public fixtureValidCase;
    /// The cases of the `valid` suite at the three leaves of `basePath`.
    uint256[] public fixtureBase;

    function setUp() public virtual {
        loops = new LeanXmssReferenceHarness();
        validPaths = LeanXmssVectors.validPaths();
        for (uint256 i; i < validPaths.length; i++) {
            for (uint256 b; b < 3; b++) {
                if (LeanXmssVectors.eq(validPaths[i], basePath(b))) fixtureBase.push(i);
            }
            if (deep()) fixtureValidCase.push(i);
        }
        assertEq(fixtureBase.length, 3);
        if (!deep()) fixtureValidCase = fixtureBase;
    }

    /// The case of the `valid` suite at one of the three leaves that most families have a case
    /// at. Every node of the path is a left child at the first and a right child at the second,
    /// and the third has both in each byte of its index.
    function basePath(uint256 b) internal pure returns (string memory) {
        return [
            "verify/valid/leaf_00000000", "verify/valid/leaf_ffffffff", "verify/valid/leaf_a5c37e19"
        ][b];
    }

    /// Whether the tests run with `FOUNDRY_PROFILE=deep`, which is for a long run.
    function deep() internal view returns (bool) {
        return LeanXmssVectors.eq(vm.envOr("FOUNDRY_PROFILE", string("default")), "deep");
    }

    // --- The verifier under test -------------------------------------------------------------

    /// Whether the verifier under test accepts the signature.
    function verifies(bytes memory key, bytes memory message, bytes memory signature)
        internal
        view
        virtual
        returns (bool);

    /// Checks that the verifier under test gives the output of a committed case.
    function checkCase(LeanXmssVectors.Case memory listed, LeanXmssVectors.VerifyCase memory c)
        internal
        view
        virtual
    {
        bool accepted = verifies(c.publicKey, c.message, c.signature);
        assertEq(accepted, listed.fails == 0, listed.path);
    }

    // --- The committed cases -----------------------------------------------------------------

    function test_LeanVmCases() public view {
        replay("leanvm");
    }

    function test_ValidCases() public view {
        replay("valid");
    }

    function test_LeafIndexCases() public view {
        replay("leaf_index");
    }

    function test_CodewordCases() public view {
        replay("codeword");
    }

    function test_TamperedCases() public view {
        replay("tampered");
    }

    function test_TransplantCases() public view {
        replay("transplant");
    }

    function test_RootCases() public view {
        replay("root");
    }

    function test_LengthCases() public view {
        replay("length");
    }

    function test_DegenerateCases() public view {
        replay("degenerate");
    }

    function test_FullKeyCases() public view {
        replay("full_key");
    }

    /// Runs the verifier under test on every case of a suite, as `cases.json` lists them, and
    /// checks that it gives the output of each one. `VectorsTest` has the number of cases of
    /// each suite.
    function replay(string memory suite) internal view {
        LeanXmssVectors.Case[] memory cases = LeanXmssVectors.casesOf(suite);
        assertGt(cases.length, 0, suite);
        for (uint256 i; i < cases.length; i++) {
            this.replayCase(cases[i]);
        }
    }

    /// Runs the verifier under test on a case. The file of the case has to say the output that
    /// follows from the checks that the list says it fails, and its signature has to be at the
    /// leaf that the list has. `VectorsTest` has that the outputs of the list follow from those
    /// checks too, and which cases have no leaf. It is a call of its own, so that a test doesn't
    /// keep the memory of every case.
    function replayCase(LeanXmssVectors.Case calldata listed) external view {
        LeanXmssVectors.VerifyCase memory c = LeanXmssVectors.load(listed.path);
        assertEq(uint8(c.output), uint8(LeanXmssVectors.outputOf(listed.fails)), listed.path);
        // A signature of fewer than four bytes has no index, and the list has null for it.
        if (c.signature.length < 4) assertEq(listed.leaf, 0, listed.path);
        else assertEq(LeanXmssBuilder.leafOf(c.signature), listed.leaf, listed.path);
        checkCase(listed, c);
    }

    // --- The sizes of the three fields -------------------------------------------------------

    /// A signature of any size from 0 to 2100 bytes but the right one is rejected. So is one
    /// with 256 bytes more and with 65,536 more, which a comparison of the low byte of the size,
    /// or of its two low bytes, takes for the right one.
    ///
    /// The signature is the valid one whose last sibling is zeros, followed by zeros. A verifier
    /// that doesn't look at the size reads zeros past the end of a short signature, so it
    /// accepts this one without its last bytes.
    function test_RejectsEveryOtherSize() public view {
        LeanXmssVectors.VerifyCase memory c =
            LeanXmssVectors.load("verify/valid/last_sibling_zeros");
        bytes memory signature = bytes.concat(c.signature, new bytes(65536));
        for (uint256 size; size <= 2100; size++) {
            setLength(signature, size);
            if (verifies(c.publicKey, c.message, signature) != (size == SIGNATURE_LENGTH)) {
                revert(string.concat("a signature of ", vm.toString(size), " bytes"));
            }
        }
        setLength(signature, SIGNATURE_LENGTH + 256);
        assertFalse(verifies(c.publicKey, c.message, signature));
        setLength(signature, SIGNATURE_LENGTH + 65536);
        assertFalse(verifies(c.publicKey, c.message, signature));
    }

    /// A public key or message of any size from 0 to 100 bytes but 36 is rejected, and so is one
    /// with 256 or 65,536 bytes more. Uses `parameter_zeros` for keys and `message_zeros` for
    /// messages so that short inputs followed by zeros still fail.
    function test_RejectsOtherKeyAndMessageSizes() public view {
        LeanXmssVectors.VerifyCase memory pkCase =
            LeanXmssVectors.load("verify/valid/parameter_zeros");
        bytes memory key = bytes.concat(pkCase.publicKey, new bytes(65536));
        for (uint256 size; size <= 100; size++) {
            setLength(key, size);
            if (verifies(key, pkCase.message, pkCase.signature) != (size == KEY_LENGTH)) {
                revert(string.concat("a public key of ", vm.toString(size), " bytes"));
            }
        }
        setLength(key, KEY_LENGTH + 256);
        assertFalse(verifies(key, pkCase.message, pkCase.signature));
        setLength(key, KEY_LENGTH + 65536);
        assertFalse(verifies(key, pkCase.message, pkCase.signature));

        LeanXmssVectors.VerifyCase memory msgCase =
            LeanXmssVectors.load("verify/valid/message_zeros");
        bytes memory message = bytes.concat(msgCase.message, new bytes(65536));
        for (uint256 size; size <= 100; size++) {
            setLength(message, size);
            if (verifies(msgCase.publicKey, message, msgCase.signature) != (size == MESSAGE_LENGTH))
            {
                revert(string.concat("a message of ", vm.toString(size), " bytes"));
            }
        }
        setLength(message, MESSAGE_LENGTH + 256);
        assertFalse(verifies(msgCase.publicKey, message, msgCase.signature));
        setLength(message, MESSAGE_LENGTH + 65536);
        assertFalse(verifies(msgCase.publicKey, message, msgCase.signature));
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
    /// 15,728. Without it they are two for each part of 18 bytes and for the index: the low bit
    /// of its first byte and the high bit of its last one, which is 220 changes. Returns how
    /// many it made.
    ///
    /// Most bits leave the digest as it was, so the whole verification runs.
    function checkChangedBits(string memory path, bool every)
        internal
        view
        returns (uint256 changes)
    {
        LeanXmssVectors.VerifyCase memory c = LeanXmssVectors.load(path);
        bytes memory key = c.publicKey;
        bytes memory message = c.message;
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
    /// byte `bit / 8` of the key, the message and the signature in a row. It changes the bytes
    /// in place and puts them back, since a copy for each bit would cost more than the
    /// verification.
    function verifiesWithChangedBit(
        bytes memory key,
        bytes memory message,
        bytes memory signature,
        uint256 bit
    ) internal view returns (bool accepted) {
        uint256 position = bit / 8;
        bytes1 flip = bytes1(uint8(1 << (bit % 8)));
        if (position < KEY_LENGTH) {
            key[position] ^= flip;
            accepted = verifies(key, message, signature);
            key[position] ^= flip;
            return accepted;
        }
        if (position < KEY_LENGTH + MESSAGE_LENGTH) {
            message[position - KEY_LENGTH] ^= flip;
            accepted = verifies(key, message, signature);
            message[position - KEY_LENGTH] ^= flip;
            return accepted;
        }
        signature[position - KEY_LENGTH - MESSAGE_LENGTH] ^= flip;
        accepted = verifies(key, message, signature);
        signature[position - KEY_LENGTH - MESSAGE_LENGTH] ^= flip;
    }

    /// Whether a bit of a case is the low bit of the first byte of its part or the high bit of
    /// the last one. The parts are the two 18-byte halves of the key, the two 18-byte halves of
    /// the message, the 4-byte index and the 105 parts of 18 bytes after it.
    function atAnEndOfItsPart(uint256 bit) internal pure returns (bool) {
        uint256 position = bit / 8;
        uint256 first = position < 72 ? position - position % N : 72;
        uint256 last = position < 72 ? first + (N - 1) : 75;
        if (position >= 76) {
            first = position - (position - 76) % N;
            last = first + (N - 1);
        }
        return (position == first && bit % 8 == 0) || (position == last && bit % 8 == 7);
    }

    /// Two of the 105 parts of 18 bytes of the signature of the valid case at `path` swapped are
    /// rejected, unless the two are equal. With `every` they are all of the 5,460 pairs, and
    /// without it the 104 pairs of parts next to each other. Returns how many it made.
    function checkSwappedParts(string memory path, bool every)
        internal
        view
        returns (uint256 swaps)
    {
        LeanXmssVectors.VerifyCase memory c = LeanXmssVectors.load(path);
        bytes memory key = c.publicKey;
        bytes memory message = c.message;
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
        for (uint256 k; k < N; k++) {
            uint256 a = LeanXmssBuilder.RANDOMIZER + N * i + k;
            uint256 b = LeanXmssBuilder.RANDOMIZER + N * j + k;
            if (signature[a] != signature[b]) same = false;
            (signature[a], signature[b]) = (signature[b], signature[a]);
        }
    }

    // --- Signatures that a test builds -------------------------------------------------------

    /// Folds a fresh sibling path from `seed` above `otk`, searches for a codeword under the
    /// reached root, and opens `otk` at its digits.
    function openWithPath(LeanXmssBuilder.OneTimeKey memory otk, bytes memory message, bytes32 seed)
        internal
        view
        returns (bytes memory key, bytes memory signature)
    {
        bytes memory path = LeanXmssBuilder.pathOf(seed);
        bytes18 reached = LeanXmssBuilder.foldPath(otk, path);
        key = LeanXmssBuilder.keyOf(reached, otk.parameter);
        bytes18 randomizer = LeanXmssBuilder.search(
            otk.parameter, reached, otk.leaf, message, seed, LeanXmssBuilder.TARGET_SUM
        );
        bytes18 digest = loops.messageDigest(randomizer, otk.parameter, reached, otk.leaf, message);
        signature = LeanXmssBuilder.openSignature(otk, randomizer, digest, path);
    }

    /// Takes a committed valid case's `(parameter, leaf, message)`: verifies that replacing its
    /// values or siblings is rejected under the old key, then builds a fresh `OneTimeKey` at the
    /// same `(parameter, leaf)` over two distinct sibling paths, searching a codeword under each
    /// reached root. Each built signature must verify and reject a random 1-bit change.
    function checkNewSignatureFromAValidCase(uint256 which, bytes32 seed) internal view {
        LeanXmssVectors.VerifyCase memory c =
            LeanXmssVectors.load(validPaths[which % validPaths.length]);
        bytes memory mutated = bytes.concat(c.signature);
        LeanXmssBuilder.fill(
            mutated, LeanXmssBuilder.VALUES, SIGNATURE_LENGTH, keccak256(abi.encode(seed, "values"))
        );
        assertFalse(verifies(c.publicKey, c.message, mutated));
        mutated = bytes.concat(c.signature);
        LeanXmssBuilder.fill(
            mutated,
            LeanXmssBuilder.SIBLINGS,
            SIGNATURE_LENGTH,
            keccak256(abi.encode(seed, "siblings"))
        );
        assertFalse(verifies(c.publicKey, c.message, mutated));

        LeanXmssBuilder.OneTimeKey memory otk = LeanXmssBuilder.buildOneTime(
            LeanXmssBuilder.parameterOf(c.publicKey), LeanXmssBuilder.leafOf(c.signature), seed
        );
        bytes memory prevKey;
        for (uint256 round; round < 2; round++) {
            bytes32 roundSeed = keccak256(abi.encode(seed, round));
            (bytes memory key, bytes memory signature) = openWithPath(otk, c.message, roundSeed);
            if (round > 0) assertFalse(verifies(prevKey, c.message, signature));
            assertTrue(verifies(key, c.message, signature));
            checkAChangedBit(key, c.message, signature, keccak256(abi.encode(roundSeed, "bit")));
            prevKey = key;
        }
    }

    /// Builds a fresh one-time key and path from `seed`, folds the path to fix `root`, picks or
    /// searches a randomizer for `sum` (or `bytes18(seed)` when `sum == 0`), and opens each chain
    /// at its digit.
    function buildCase(
        bytes18 parameter,
        uint32 leaf,
        bytes memory message,
        bytes32 seed,
        uint256 sum
    )
        internal
        view
        returns (bytes memory key, bytes memory signature, bytes18 digest, bytes18 reached)
    {
        LeanXmssBuilder.OneTimeKey memory otk = LeanXmssBuilder.buildOneTime(parameter, leaf, seed);
        bytes memory path = LeanXmssBuilder.pathOf(seed);
        reached = LeanXmssBuilder.foldPath(otk, path);
        key = LeanXmssBuilder.keyOf(reached, parameter);
        bytes18 randomizer = sum != 0
            ? LeanXmssBuilder.search(parameter, reached, leaf, message, seed, sum)
            : bytes18(seed);
        digest = loops.messageDigest(randomizer, parameter, reached, leaf, message);
        signature = LeanXmssBuilder.openSignature(otk, randomizer, digest, path);
    }

    /// A signature at a leaf of one of the shapes of `leafOfRun`, with a parameter and a message
    /// of its own and the randomizer that a search finds for them. The verifier under test
    /// accepts it under the root that its chains and path reach, and rejects it with a changed
    /// bit.
    function checkNewSignatureAtAnyLeaf(uint32 leaf, uint8 shape, bytes32 seed) internal view {
        bytes memory message = LeanXmssBuilder.messageOf(seed);
        (bytes memory key, bytes memory signature,,) = buildCase(
            parameterOfRun(shape, seed),
            leafOfRun(leaf, shape),
            message,
            seed,
            LeanXmssBuilder.TARGET_SUM
        );
        assertTrue(verifies(key, message, signature));
        checkAChangedBit(key, message, signature, seed);
    }

    /// A signature whose digest isn't a codeword, under the key with the root that its chains
    /// reach, so only the codeword check rejects it. The digits of the digest sum to 146, to
    /// 148, which a search finds, or to what the first randomizer gives.
    function checkDigestThatIsNotACodeword(uint32 leaf, uint8 shape, uint8 kind, bytes32 seed)
        internal
        view
    {
        bytes memory message = LeanXmssBuilder.messageOf(seed);
        uint256 sum = [uint256(146), 148, 0][kind % 3];
        (bytes memory key, bytes memory signature, bytes18 digest, bytes18 reached) =
            buildCase(parameterOfRun(shape, seed), leafOfRun(leaf, shape), message, seed, sum);
        uint256[72] memory digits = loops.digits(digest);
        uint256 found;
        for (uint256 i; i < digits.length; i++) {
            found += digits[i];
        }
        // The first randomizer gives a codeword about once in 130,000 runs.
        vm.assume(found != LeanXmssBuilder.TARGET_SUM);
        if (sum != 0) assertEq(found, sum);
        (bool codeword, bytes18 checkedRoot) = loops.root(key, message, signature);
        assertFalse(codeword);
        assertEq(checkedRoot, reached);
        assertFalse(verifies(key, message, signature));
    }

    /// Random bytes are rejected, by the verifier under test and by the one with loops: a
    /// signature of any size up to 2400 bytes, one of the right size, and one of the right size
    /// at leaf 0.
    function checkRandomBytes(uint8 kind, bytes32 seed) internal view {
        uint256 size = SIGNATURE_LENGTH;
        if (kind % 3 == 0) size = uint256(keccak256(abi.encode(seed, "size"))) % 2401;
        bytes memory signature = new bytes(size);
        LeanXmssBuilder.fill(signature, 0, size, seed);
        if (kind % 3 == 2) {
            for (uint256 i; i < 4; i++) {
                signature[i] = 0;
            }
        }
        bytes memory key = new bytes(KEY_LENGTH);
        LeanXmssBuilder.fill(key, 0, KEY_LENGTH, keccak256(abi.encode(seed, "key")));
        bytes memory message = new bytes(MESSAGE_LENGTH);
        LeanXmssBuilder.fill(message, 0, MESSAGE_LENGTH, keccak256(abi.encode(seed, "message")));
        assertFalse(loops.verify(key, message, signature));
        assertFalse(verifies(key, message, signature));
    }

    /// The verifier under test rejects a case that verifies with one bit changed, which `seed`
    /// picks among the bits of the key, the message and the signature.
    function checkAChangedBit(
        bytes memory key,
        bytes memory message,
        bytes memory signature,
        bytes32 seed
    ) internal view {
        uint256 bit =
            uint256(keccak256(abi.encode(seed, "changed bit"))) % BITS;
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
    function parameterOfRun(uint8 shape, bytes32 seed) internal pure returns (bytes18) {
        if (shape >> 4 == 0) return bytes18(0);
        if (shape >> 4 == 1) return bytes18(type(uint144).max);
        return bytes18(keccak256(abi.encode(seed, "parameter")));
    }

    // --- Windows of consecutive leaves --------------------------------------------------------

    /// The bytes of an input of a sweep: `key (36) ‖ message (36) ‖ signature (1894)`.
    uint256 internal constant SWEEP_INPUT = KEY_LENGTH + MESSAGE_LENGTH + SIGNATURE_LENGTH;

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
        bytes key;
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
        part.key = inputs[:KEY_LENGTH];
        part.first = LeanXmssBuilder.leafOf(
            inputs[KEY_LENGTH + MESSAGE_LENGTH:KEY_LENGTH + MESSAGE_LENGTH + 4]
        );
        part.leastGas = type(uint256).max;
        for (uint256 i; i < part.signatures; i++) {
            bytes calldata input = inputs[i * SWEEP_INPUT:(i + 1) * SWEEP_INPUT];
            assertEq(input[:KEY_LENGTH], part.key);
            assertEq(
                LeanXmssBuilder.leafOf(
                    input[KEY_LENGTH + MESSAGE_LENGTH:KEY_LENGTH + MESSAGE_LENGTH + 4]
                ),
                part.first + i
            );
            assertTrue(
                verifies(
                    part.key,
                    input[KEY_LENGTH:KEY_LENGTH + MESSAGE_LENGTH],
                    input[KEY_LENGTH + MESSAGE_LENGTH:]
                )
            );
            // The frame of the verifier is the last call that `verifies` made.
            uint256 gas = vm.lastFrameGas().gasTotalUsed;
            if (gas < part.leastGas) part.leastGas = gas;
            if (gas > part.mostGas) part.mostGas = gas;
        }
    }
}

/// The interface of the two verifiers in Solidity, behind their harnesses.
interface SolidityVerifier {
    function verify(bytes calldata publicKey, bytes calldata message, bytes calldata signature)
        external
        view
        returns (bool);
}

/// What a verifier in Solidity has to pass besides: its public key, message and signature are
/// arguments of dynamic size in the calldata, so the tests put them at other places there.
abstract contract SolidityVerifierConformance is VerifierConformance {
    /// The verifier under test, behind `verify(bytes, bytes, bytes)`.
    address internal verifier;

    function verifies(bytes memory key, bytes memory message, bytes memory signature)
        internal
        view
        virtual
        override
        returns (bool)
    {
        return SolidityVerifier(verifier).verify(key, message, signature);
    }

    /// The answer doesn't depend on where the public key, message and signature are in the
    /// calldata. It is the same after 0 to 40 bytes of `0xff`, so at offsets that aren't a
    /// multiple of 32, and with the signature ending where the calldata ends, with no padding,
    /// or followed by `0xff`. The cases are one that verifies and one that only the root rejects.
    function test_TheAnswerDoesNotDependOnThePlaceInTheCalldata() public view {
        string[2] memory paths =
            ["verify/valid/leaf_ffffffff", "leanvm/xmss/verify/verify_reject_last_path_node"];
        bytes memory ones = filler(100);
        for (uint256 p; p < paths.length; p++) {
            LeanXmssVectors.VerifyCase memory c = LeanXmssVectors.load(paths[p]);
            bool expected = c.output == LeanXmssVectors.Output.True;
            for (uint256 pad; pad <= 40; pad++) {
                assertEq(
                    verifiesAt(c, KEY_LENGTH, MESSAGE_LENGTH, SIGNATURE_LENGTH, pad, ""),
                    expected,
                    paths[p]
                );
                assertEq(
                    verifiesAt(c, KEY_LENGTH, MESSAGE_LENGTH, SIGNATURE_LENGTH, pad, ones),
                    expected,
                    paths[p]
                );
            }
        }
    }

    /// A public key, message, or signature of one byte fewer or one byte more is rejected even
    /// when all the valid bytes follow in the calldata. A verifier that reads the bytes without
    /// looking at the length accepts them.
    function test_RejectsAnotherSizeWhateverFollowsInTheCalldata() public view {
        LeanXmssVectors.VerifyCase memory c = LeanXmssVectors.load("verify/valid/leaf_ffffffff");
        for (uint256 pad = 1; pad <= 33; pad += 16) {
            assertTrue(verifiesAt(c, KEY_LENGTH, MESSAGE_LENGTH, SIGNATURE_LENGTH, pad, ""));
            assertFalse(verifiesAt(c, KEY_LENGTH - 1, MESSAGE_LENGTH, SIGNATURE_LENGTH, pad, ""));
            assertFalse(verifiesAt(c, KEY_LENGTH + 1, MESSAGE_LENGTH, SIGNATURE_LENGTH, pad, ""));
            assertFalse(verifiesAt(c, KEY_LENGTH, MESSAGE_LENGTH - 1, SIGNATURE_LENGTH, pad, ""));
            assertFalse(verifiesAt(c, KEY_LENGTH, MESSAGE_LENGTH + 1, SIGNATURE_LENGTH, pad, ""));
            assertFalse(verifiesAt(c, KEY_LENGTH, MESSAGE_LENGTH, SIGNATURE_LENGTH - 1, pad, ""));
            assertFalse(
                verifiesAt(c, KEY_LENGTH, MESSAGE_LENGTH, SIGNATURE_LENGTH - 1, pad, filler(64))
            );
            assertFalse(
                verifiesAt(c, KEY_LENGTH, MESSAGE_LENGTH, SIGNATURE_LENGTH + 1, pad, hex"00")
            );
            assertFalse(
                verifiesAt(c, KEY_LENGTH, MESSAGE_LENGTH, SIGNATURE_LENGTH + 1, pad, filler(64))
            );
        }
    }

    /// Whether the verifier accepts a case whose public key, message and signature are each
    /// preceded in the calldata by `pad` bytes of `0xff`, with `keySize`, `msgSize` and `sigSize`
    /// as their lengths, and `tail` after the signature bytes.
    function verifiesAt(
        LeanXmssVectors.VerifyCase memory c,
        uint256 keySize,
        uint256 msgSize,
        uint256 sigSize,
        uint256 pad,
        bytes memory tail
    ) internal view returns (bool) {
        bytes memory data;
        {
            uint256 keyOffset = 0x60 + pad;
            uint256 msgOffset = keyOffset + 0x20 + c.publicKey.length + pad;
            uint256 sigOffset = msgOffset + 0x20 + c.message.length + pad;
            data =
                abi.encodePacked(SolidityVerifier.verify.selector, keyOffset, msgOffset, sigOffset);
        }
        bytes memory padding = filler(pad);
        data = bytes.concat(
            data,
            abi.encodePacked(padding, keySize, c.publicKey),
            abi.encodePacked(padding, msgSize, c.message),
            abi.encodePacked(padding, sigSize, c.signature, tail)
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
