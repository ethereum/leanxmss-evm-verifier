// SPDX-License-Identifier: MIT
pragma solidity 0.8.38;

import {LeanXmssBuilder} from "./helpers/LeanXmssBuilder.sol";
import {LeanXmssVectors} from "./helpers/LeanXmssVectors.sol";
import {SysAsmBytecode} from "./helpers/SysAsm.sol";
import {CodewordCheckConformance} from "./CodewordCheckConformance.sol";
import {VerifierConformance} from "./VerifierConformance.sol";

/// Runs the tests of `VerifierConformance` on the leanXMSS verifier of ethereum/sys-asm, which is
/// written in geas. The registration contracts of sys-asm include it to check a proof of
/// possession, and sys-asm has no other verifier to compare it with.
///
/// sys-asm assembles the verifier behind a test wrapper, in three builds, and each one has a
/// contract here:
///
///   `SysAsmWrapperTest`           `leanxmss_test`, with `key ‖ message ‖ signature`
///   `SysAsmBuilderOffsetsTest`    `leanxmss_builder_test`
///   `SysAsmValidatorOffsetsTest`  `leanxmss_validator_test`
///
/// A contract doesn't run the verifier as the first build does. It has the key at offset 48 of
/// its calldata and the signature at 80 or 112, and it runs the verifier after other code wrote
/// memory. It also only gives it leaf 0. So the other two builds have the offsets of each
/// contract, and they run the verifier at every leaf in memory full of `0xff`. They revert with
/// data if the verifier touches memory past the end that it declares, which fails every test
/// here.
///
/// A build returns the word 1 for a signature that verifies, and reverts with no data for
/// anything else.
abstract contract SysAsmBuildConformance is VerifierConformance, SysAsmBytecode {
    address internal constant WRAPPER = address(uint160(uint256(keccak256("leanxmss_test"))));

    /// The most that the chains add to the gas of a verification, which
    /// `test_GasBoundIsTheMostOfTheModel` works out from `chainGas`: 29 chains at digit 1.
    uint256 internal constant GAS_OF_THE_CHAINS_AT_MOST = 29;

    function setUp() public virtual override {
        super.setUp();
        vm.etch(WRAPPER, sysAsmCode(build()));
    }

    // --- The build under test ----------------------------------------------------------------

    /// The directory of the build in `test/sys-asm`.
    function build() internal pure virtual returns (string memory);

    /// The calldata of the build for a key, a message and a signature, of any sizes.
    function input(bytes memory key, bytes memory message, bytes memory signature)
        internal
        pure
        returns (bytes memory)
    {
        return buildInput(build(), key, message, signature);
    }

    /// The size of the calldata that the build takes.
    function inputLength() internal pure returns (uint256) {
        return buildInputLength(build());
    }

    /// The opcodes of the build, besides the ones that push, DUP and SWAP.
    function opcodes() internal pure virtual returns (bytes memory);

    /// The gas of the frame of the build for a signature that verifies with every chain at
    /// digit 2 or 3. `scripts/gas-model.py` finds it again after a change of the verifier, as
    /// the gas at leaf 0, with the numbers of `chainGas`.
    function gasOfAVerification() internal pure virtual returns (uint256);

    /// The most that a call to the build takes. A signature that doesn't verify costs no more:
    /// it does the same or it stops before. Every call of these tests is checked against it.
    function gasBound() internal pure returns (uint256) {
        return gasOfAVerification() + GAS_OF_THE_CHAINS_AT_MOST;
    }

    /// The calldata of a build is a new copy of the three fields. A test that changes every bit
    /// of a case verifies 12,960 times, and the copies would be 21 MB of memory, which costs
    /// more than the test has. So the memory of each call is given back after it.
    function verifies(bytes32 key, bytes32 message, bytes memory signature)
        internal
        view
        override
        returns (bool accepted)
    {
        uint256 free;
        assembly ("memory-safe") {
            free := mload(0x40)
        }
        accepted = accepts(input(bytes.concat(key), bytes.concat(message), signature));
        assembly ("memory-safe") {
            mstore(0x40, free)
        }
    }

    /// A build takes the key, the message and the signature at fixed places of its calldata, so
    /// it can be given a key or a message of another size, and it has to reject them.
    function checkOtherSizes(bytes memory key, bytes memory message, bytes memory signature)
        internal
        view
        override
    {
        assertFalse(accepts(input(key, message, signature)));
    }

    /// Calls the build, and returns whether it accepted the calldata. No call takes more gas
    /// than the bound.
    function accepts(bytes memory data) internal view returns (bool ok) {
        ok = wrapperAccepts(WRAPPER, data);
        assertLe(vm.lastFrameGas().gasTotalUsed, gasBound());
    }

    // --- The calldata ------------------------------------------------------------------------

    /// The build rejects calldata of any size from 0 to 1700 bytes but the right one, and
    /// calldata with 256 bytes more and with 65,536 more. The calldata is the valid case whose
    /// last sibling is zeros, followed by zeros, so a build that doesn't look at the size
    /// accepts it without its last bytes. `test_RejectsEveryOtherSize` has the sizes of the
    /// signature alone, and this one also has the ones where the key and the message are short.
    function test_RejectsCalldataOfEveryOtherSize() public view {
        LeanXmssVectors.VerifyCase memory c =
            LeanXmssVectors.load("verify/valid/last_sibling_zeros");
        bytes memory data =
            bytes.concat(input(c.publicKey, c.message, c.signature), new bytes(65536));
        for (uint256 size; size <= 1700; size++) {
            setLength(data, size);
            if (accepts(data) != (size == inputLength())) {
                revert(string.concat("calldata of ", vm.toString(size), " bytes"));
            }
        }
        setLength(data, inputLength() + 256);
        assertFalse(accepts(data));
        setLength(data, inputLength() + 65536);
        assertFalse(accepts(data));
    }

    /// The code of the build only has the opcodes of its list: arithmetic and bit operations,
    /// the hash, reads of the calldata, memory, jumps, the stack, and a return or a revert. It
    /// has no storage, no call, no log and nothing that reads the state of the chain. The list
    /// is exact, so it changes with the code of sys-asm.
    function test_OnlyHasTheOpcodesOfAVerification() public view {
        checkOpcodes(WRAPPER.code, opcodes());
    }

    // --- What a verification costs ------------------------------------------------------------
    //
    // The verifier of sys-asm has one loop for the path, with the same code at every level and
    // on both sides, and no code for index zero. So the gas of a signature that verifies doesn't
    // depend on its leaf, and the chains are all the model has.

    /// What a chain adds to the gas at a digit. It is counted against chains at digits 2 and 3
    /// that take the same steps, which add nothing. The digits of a codeword sum to 133, so
    /// every signature that verifies has the same 59 chain steps. What differs is the tests that
    /// a chain makes to find its digit: one at 3, two at 2, and three at 1 and at 0, at 23 gas
    /// each. Three steps in one chain take one test fewer than in three chains. And the step
    /// that leaves position 2 is one gas cheaper than the other two, since its buffer is at
    /// address 0, which a `PUSH0` gives.
    function chainGas(uint256 digit) internal pure returns (int256) {
        return [int256(-21), 1, 0, 0][digit];
    }

    /// What a signature that verifies costs, from the digits of its digest.
    function modelGas(uint256[64] memory digits) internal pure returns (uint256) {
        int256 gas = int256(gasOfAVerification());
        for (uint256 chain; chain < digits.length; chain++) {
            gas += chainGas(digits[chain]);
        }
        return uint256(gas);
    }

    /// The model gives the gas of each of the 233 cases that verify, to the unit. They are at
    /// leaves of every shape and take every chain at every digit, so the model has what a
    /// verification does. With `LEANXMSS_PRINT_GAS` the test prints what `scripts/gas-model.py`
    /// reads.
    function test_GasOfAValidCaseIsWhatTheModelGives() public {
        bool print = vm.envOr("LEANXMSS_PRINT_GAS", false);
        for (uint256 i; i < validPaths.length; i++) {
            (uint256 gas, uint32 leaf, uint256[64] memory digits) = this.gasOfCase(validPaths[i]);
            if (print) emit log_string(gasLine(gas, leaf, digits));
            else assertEq(gas, modelGas(digits), validPaths[i]);
        }
    }

    /// `GAS_OF_THE_CHAINS_AT_MOST` is the most that the model gives for the chains, over the
    /// digits with 59 chain steps: each number of the 64 chains at digits 0 and 1, with the rest
    /// of the steps at digit 2.
    function test_GasBoundIsTheMostOfTheModel() public pure {
        int256 most = type(int256).min;
        for (uint256 zeros; 3 * zeros <= 59; zeros++) {
            for (uint256 ones; 3 * zeros + 2 * ones <= 59; ones++) {
                uint256 twos = 59 - 3 * zeros - 2 * ones;
                if (zeros + ones + twos > 64) continue;
                int256 gas = int256(zeros) * chainGas(0) + int256(ones) * chainGas(1);
                gas += int256(twos) * chainGas(2);
                if (gas > most) most = gas;
            }
        }
        assertEq(uint256(most), GAS_OF_THE_CHAINS_AT_MOST);
    }

    /// The gas that the build takes on a case that verifies, with its leaf and its digits.
    function gasOfCase(string calldata path)
        external
        view
        returns (uint256 gas, uint32 leaf, uint256[64] memory digits)
    {
        LeanXmssVectors.VerifyCase memory c = LeanXmssVectors.load(path);
        bytes32 key = bytes32(c.publicKey);
        assertTrue(wrapperAccepts(WRAPPER, input(c.publicKey, c.message, c.signature)), path);
        gas = vm.lastFrameGas().gasTotalUsed;
        leaf = LeanXmssBuilder.leafOf(c.signature);
        digits = loops.digits(
            loops.messageDigest(
                LeanXmssBuilder.parameterOf(key),
                leaf,
                bytes32(c.message),
                LeanXmssBuilder.randomizerOf(c.signature)
            )
        );
    }

    /// `gas <gas> <leaf> <the 64 digits>`.
    function gasLine(uint256 gas, uint32 leaf, uint256[64] memory digits)
        internal
        pure
        returns (string memory line)
    {
        line = string.concat("gas ", vm.toString(gas), " ", vm.toString(uint256(leaf)), " ");
        for (uint256 chain; chain < digits.length; chain++) {
            line = string.concat(line, vm.toString(digits[chain]));
        }
    }

    /// With less gas than a verification takes, the build never returns the word 1: at each gas
    /// limit from zero up to that gas, the call fails with no data. With exactly that gas it
    /// returns 1. The cases are at leaf 0 and at the last leaf.
    function test_NeverAcceptsWithLessGasThanAVerificationTakes() public view {
        string[2] memory paths = ["verify/valid/leaf_00000000", "verify/valid/leaf_ffffffff"];
        for (uint256 p; p < paths.length; p++) {
            LeanXmssVectors.VerifyCase memory c = LeanXmssVectors.load(paths[p]);
            bytes memory data = input(c.publicKey, c.message, c.signature);
            assertTrue(accepts(data), paths[p]);
            uint256 needed = vm.lastFrameGas().gasTotalUsed;
            for (uint256 gas; gas < needed; gas++) {
                (bool ok, bytes memory out) = WRAPPER.staticcall{gas: gas}(data);
                if (ok || out.length != 0) {
                    revert(string.concat(paths[p], " with ", vm.toString(gas), " gas"));
                }
            }
            (bool accepted, bytes memory word) = WRAPPER.staticcall{gas: needed}(data);
            assertTrue(accepted, paths[p]);
            assertEq(word, abi.encode(uint256(1)), paths[p]);
        }
    }

    // --- Changed bits and swapped parts ------------------------------------------------------

    function table_RejectsEveryChangedBit(uint256 validCase) public view {
        assertEq(checkChangedBits(validPaths[validCase], true), BITS);
    }

    function table_RejectsEverySwappedPart(uint256 validCase) public view {
        assertEq(checkSwappedParts(validPaths[validCase], true), PARTS * (PARTS - 1) / 2);
    }
}

/// The build that takes `key (32) ‖ message (32) ‖ signature (1556)`, in new memory.
contract SysAsmWrapperTest is SysAsmBuildConformance {
    function build() internal pure override returns (string memory) {
        return WRAPPER_BUILD;
    }

    /// ADD, MUL, ISZERO, AND, OR, XOR, BYTE, SHL, SHR, KECCAK256, CALLDATALOAD, CALLDATASIZE,
    /// CALLDATACOPY, POP, MSTORE, JUMPI, JUMPDEST, RETURN and REVERT.
    function opcodes() internal pure override returns (bytes memory) {
        return hex"0102151617181a1b1c203536375052575bf3fd";
    }

    function gasOfAVerification() internal pure override returns (uint256) {
        return 17_023;
    }

    // --- Signatures that a test builds -------------------------------------------------------

    /// forge-config: default.fuzz.runs = 256
    /// forge-config: deep.fuzz.runs = 10000
    function testFuzz_NewSignatureFromAValidCase(uint256 which, bytes32 seed) public view {
        checkNewSignatureFromAValidCase(which, seed);
    }

    /// forge-config: default.fuzz.runs = 16
    /// forge-config: deep.fuzz.runs = 1000
    function testFuzz_NewSignatureAtAnyLeaf(uint32 leaf, uint8 shape, bytes32 seed) public view {
        checkNewSignatureAtAnyLeaf(leaf, shape, seed);
    }

    /// forge-config: default.fuzz.runs = 16
    /// forge-config: deep.fuzz.runs = 1000
    function testFuzz_RejectsADigestThatIsNotACodeword(
        uint32 leaf,
        uint8 shape,
        uint8 kind,
        bytes32 seed
    ) public view {
        checkDigestThatIsNotACodeword(leaf, shape, kind, seed);
    }

    /// forge-config: default.fuzz.runs = 256
    /// forge-config: deep.fuzz.runs = 10000
    function testFuzz_RejectsRandomBytes(uint8 kind, bytes32 seed) public view {
        checkRandomBytes(kind, seed);
    }
}

/// What the two builds with the offsets of a contract share. Their calldata is
///
///   message (32) ‖ 16 bytes ‖ key (32) ‖ filler ‖ signature (1556)
///
/// and they read neither the 16 bytes nor the filler. In a request those are the end of the BLS
/// key and, for a validator, the 32 bytes that the proof doesn't sign. Here they are a hash of
/// the three fields, so they change with every call.
abstract contract SysAsmOffsetsConformance is SysAsmBuildConformance {
    /// The ones of the first build and NOT, MLOAD and MSIZE, which fill memory with `0xff` and
    /// check what the verifier left of it.
    function opcodes() internal pure override returns (bytes memory) {
        return hex"010215161718191a1b1c20353637505152575b59f3fd";
    }

    /// A build gives the answer of a case whatever the bytes that it doesn't read are: zeros,
    /// `0xff`, and a hash. The cases are two that verify, one whose digest isn't a codeword and
    /// one that only the root rejects.
    function test_TheAnswerDoesNotDependOnTheBytesItDoesNotRead() public view {
        string[4] memory paths = [
            "verify/valid/leaf_00000000",
            "verify/valid/leaf_ffffffff",
            "leanvm/xmss/verify/verify_reject_message",
            "leanvm/xmss/verify/verify_reject_last_path_node"
        ];
        for (uint256 p; p < paths.length; p++) {
            LeanXmssVectors.VerifyCase memory c = LeanXmssVectors.load(paths[p]);
            bool expected = c.output == LeanXmssVectors.Output.True;
            bytes memory data = input(c.publicKey, c.message, c.signature);
            assertEq(accepts(data), expected, paths[p]);
            for (uint256 value; value < 2; value++) {
                for (uint256 i = 32; i < 80 + fillerLength(build()); i++) {
                    if (i < 48 || i >= 80) data[i] = value == 0 ? bytes1(0) : bytes1(0xff);
                }
                assertEq(accepts(data), expected, paths[p]);
            }
        }
    }
}

/// The build with the offsets of the builder contract, where the signature follows the key.
contract SysAsmBuilderOffsetsTest is SysAsmOffsetsConformance {
    function build() internal pure override returns (string memory) {
        return BUILDER_BUILD;
    }

    function gasOfAVerification() internal pure override returns (uint256) {
        return 18_917;
    }

    // --- Signatures that a test builds -------------------------------------------------------

    /// forge-config: default.fuzz.runs = 256
    /// forge-config: deep.fuzz.runs = 10000
    function testFuzz_NewSignatureFromAValidCase(uint256 which, bytes32 seed) public view {
        checkNewSignatureFromAValidCase(which, seed);
    }

    /// forge-config: default.fuzz.runs = 16
    /// forge-config: deep.fuzz.runs = 1000
    function testFuzz_NewSignatureAtAnyLeaf(uint32 leaf, uint8 shape, bytes32 seed) public view {
        checkNewSignatureAtAnyLeaf(leaf, shape, seed);
    }

    /// forge-config: default.fuzz.runs = 16
    /// forge-config: deep.fuzz.runs = 1000
    function testFuzz_RejectsADigestThatIsNotACodeword(
        uint32 leaf,
        uint8 shape,
        uint8 kind,
        bytes32 seed
    ) public view {
        checkDigestThatIsNotACodeword(leaf, shape, kind, seed);
    }

    /// forge-config: default.fuzz.runs = 256
    /// forge-config: deep.fuzz.runs = 10000
    function testFuzz_RejectsRandomBytes(uint8 kind, bytes32 seed) public view {
        checkRandomBytes(kind, seed);
    }
}

/// The build with the offsets of the validator contract, where 32 bytes are between the key and
/// the signature.
contract SysAsmValidatorOffsetsTest is SysAsmOffsetsConformance {
    function build() internal pure override returns (string memory) {
        return VALIDATOR_BUILD;
    }

    function gasOfAVerification() internal pure override returns (uint256) {
        return 18_917;
    }

    // --- Signatures that a test builds -------------------------------------------------------

    /// forge-config: default.fuzz.runs = 256
    /// forge-config: deep.fuzz.runs = 10000
    function testFuzz_NewSignatureFromAValidCase(uint256 which, bytes32 seed) public view {
        checkNewSignatureFromAValidCase(which, seed);
    }

    /// forge-config: default.fuzz.runs = 16
    /// forge-config: deep.fuzz.runs = 1000
    function testFuzz_NewSignatureAtAnyLeaf(uint32 leaf, uint8 shape, bytes32 seed) public view {
        checkNewSignatureAtAnyLeaf(leaf, shape, seed);
    }

    /// forge-config: default.fuzz.runs = 16
    /// forge-config: deep.fuzz.runs = 1000
    function testFuzz_RejectsADigestThatIsNotACodeword(
        uint32 leaf,
        uint8 shape,
        uint8 kind,
        bytes32 seed
    ) public view {
        checkDigestThatIsNotACodeword(leaf, shape, kind, seed);
    }

    /// forge-config: default.fuzz.runs = 256
    /// forge-config: deep.fuzz.runs = 10000
    function testFuzz_RejectsRandomBytes(uint8 kind, bytes32 seed) public view {
        checkRandomBytes(kind, seed);
    }
}

/// Runs the tests of `CodewordCheckConformance` on the codeword check of the verifier of sys-asm,
/// which sys-asm assembles alone behind a wrapper, `leanxmss_codeword_test`. The wrapper takes a
/// hash of 32 bytes. It returns the word 1 when the digest, which is the first 16 bytes, is a
/// codeword, and reverts with no data otherwise.
///
/// The check has no hash in it, so this is where it runs on the digests that no signature has:
/// a check that leaves out a bit of the sum accepts a sum like 5 or 165.
contract SysAsmCodewordCheckTest is CodewordCheckConformance, SysAsmBytecode {
    address internal constant CHECK = address(uint160(uint256(keccak256(bytes(CODEWORD_BUILD)))));

    function setUp() public override {
        super.setUp();
        vm.etch(CHECK, sysAsmCode(CODEWORD_BUILD));
    }

    /// The check takes the whole hash and drops its second half itself. So that half is at
    /// zero, at `0xff` and at a hash of the digest, and the answer has to be the same.
    function isCodeword(bytes16 digest) internal view override returns (bool answer) {
        answer = wrapperAccepts(CHECK, bytes.concat(digest, bytes16(0)));
        bytes16 ones = bytes16(type(uint128).max);
        assertEq(wrapperAccepts(CHECK, bytes.concat(digest, ones)), answer);
        bytes16 other = bytes16(keccak256(abi.encode(digest)));
        assertEq(wrapperAccepts(CHECK, bytes.concat(digest, other)), answer);
    }

    /// The wrapper takes 32 bytes and no other size: a codeword followed by zeros is rejected at
    /// every size from 0 to 100 bytes but 32, and with 256 bytes more and with 65,536 more.
    function test_RejectsCalldataOfEveryOtherSize() public view {
        uint8[64] memory digits;
        for (uint256 k; k < TARGET_SUM; k++) {
            digits[k / 3]++;
        }
        bytes memory data = bytes.concat(LeanXmssBuilder.digestOf(digits), new bytes(16 + 65536));
        for (uint256 size; size <= 100; size++) {
            assembly ("memory-safe") {
                mstore(data, size)
            }
            assertEq(wrapperAccepts(CHECK, data), size == 32, vm.toString(size));
        }
        assembly ("memory-safe") {
            mstore(data, 288)
        }
        assertFalse(wrapperAccepts(CHECK, data));
        assembly ("memory-safe") {
            mstore(data, 65568)
        }
        assertFalse(wrapperAccepts(CHECK, data));
    }

    /// The code only has ADD, MUL, AND, XOR, BYTE, SHR, CALLDATALOAD, CALLDATASIZE, POP, MSTORE,
    /// JUMPI, JUMPDEST, RETURN and REVERT, besides the opcodes that push, DUP and SWAP.
    function test_OnlyHasTheOpcodesOfTheCheck() public view {
        checkOpcodes(CHECK.code, hex"010216181a1c35365052575bf3fd");
    }
}
