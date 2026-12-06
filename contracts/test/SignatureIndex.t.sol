// SPDX-License-Identifier: MIT
pragma solidity 0.8.38;

import {Test} from "forge-std/Test.sol";
import {LeanXmssBuilder} from "./helpers/LeanXmssBuilder.sol";
import {LeanXmssHarness} from "./helpers/LeanXmssHarnesses.sol";
import {LeanXmssSuites} from "./helpers/LeanXmssSuites.sol";
import {LeanXmssVectors} from "./helpers/LeanXmssVectors.sol";

/// Tests of `LeanXmss.signatureIndex`, which reads the leaf index of a signature without
/// verifying it. `UnrolledVerifierTest` has the tests of `LeanXmss.verify`.
contract SignatureIndexTest is Test {
    uint256 internal constant SIGNATURE_LENGTH = LeanXmssBuilder.SIGNATURE_LENGTH;

    LeanXmssHarness internal harness;

    function setUp() public {
        harness = new LeanXmssHarness();
    }

    /// The index of every committed case whose signature has the right size is the leaf that
    /// `LeanXmssSuites` names for it, whether the signature verifies or not.
    function test_SignatureIndexOfEveryCase() public view {
        LeanXmssSuites.Case[] memory cases = LeanXmssSuites.all();
        uint256 read;
        for (uint256 i; i < cases.length; i++) {
            if (this.signatureIndexOfCase(cases[i])) read++;
        }
        // 21 cases have a signature of another size.
        assertEq(read, cases.length - 21);
    }

    /// Reads the index of a case. Returns false for a signature of another size, which has to
    /// revert with no data. It is a call of its own, so that the test doesn't keep the memory of
    /// every case.
    function signatureIndexOfCase(LeanXmssSuites.Case calldata listed)
        external
        view
        returns (bool)
    {
        LeanXmssVectors.VerifyCase memory c = LeanXmssVectors.load(LeanXmssSuites.path(listed));
        (bool ok, bytes memory data) =
            address(harness).staticcall(abi.encodeCall(harness.signatureIndex, (c.signature)));
        assertEq(ok, c.signature.length == SIGNATURE_LENGTH, listed.name);
        if (ok) assertEq(abi.decode(data, (uint32)), listed.leaf, listed.name);
        else assertEq(data.length, 0, listed.name);
        return ok;
    }

    /// The index is the first four bytes as a little-endian number, whatever the bytes after
    /// them are, and the word that `signatureIndex` leaves has nothing above its 32 bits. The
    /// bytes after the index are zeros, `0xff`, which the function must not take for a part of
    /// the index, or random.
    function testFuzz_SignatureIndex(uint32 leaf, uint8 kind, bytes32 seed) public view {
        if (kind % 4 == 0) leaf |= 0x80000000;
        bytes memory signature = new bytes(SIGNATURE_LENGTH);
        if (kind % 3 == 1) LeanXmssBuilder.fill(signature, 0, SIGNATURE_LENGTH, seed);
        for (uint256 i; i < SIGNATURE_LENGTH; i++) {
            if (kind % 3 == 2) signature[i] = 0xff;
            if (i < 4) signature[i] = bytes1(uint8(leaf >> (8 * i)));
        }
        assertEq(harness.signatureIndex(signature), leaf);
        assertEq(harness.signatureIndexWord(signature), leaf);
    }

    /// Each byte of the index has its place: the first one is the lowest.
    function test_SignatureIndexIsLittleEndian() public view {
        bytes memory signature = new bytes(SIGNATURE_LENGTH);
        (signature[0], signature[1], signature[2], signature[3]) = (0x04, 0x03, 0x02, 0x81);
        assertEq(harness.signatureIndex(signature), 0x81020304);
        assertEq(harness.signatureIndexWord(signature), 0x81020304);
    }

    /// `signatureIndex` reverts with no data for a signature of any size from 0 to 1700 bytes
    /// but the right one, and for one with 256 or 65,536 bytes more.
    function test_SignatureIndexRevertsForEveryOtherSize() public view {
        bytes memory signature = new bytes(SIGNATURE_LENGTH + 65536);
        for (uint256 size; size <= 1700; size++) {
            checkSize(signature, size);
        }
        checkSize(signature, SIGNATURE_LENGTH + 256);
        checkSize(signature, SIGNATURE_LENGTH + 65536);
    }

    function checkSize(bytes memory signature, uint256 size) internal view {
        assembly ("memory-safe") {
            mstore(signature, size)
        }
        (bool ok, bytes memory data) =
            address(harness).staticcall(abi.encodeCall(harness.signatureIndex, (signature)));
        assertEq(ok, size == SIGNATURE_LENGTH, vm.toString(size));
        if (!ok) assertEq(data.length, 0, vm.toString(size));
    }

    /// The index doesn't depend on where the signature is in the calldata: after 0 to 40 bytes
    /// of `0xff`, so at offsets that aren't a multiple of 32, and with `0xff` after it.
    function test_SignatureIndexAtAnyPlaceInTheCalldata() public view {
        bytes memory signature = new bytes(SIGNATURE_LENGTH);
        (signature[0], signature[1], signature[2], signature[3]) = (0x19, 0x7e, 0xc3, 0xa5);
        for (uint256 pad; pad <= 40; pad++) {
            bytes memory ones = new bytes(pad);
            for (uint256 i; i < pad; i++) {
                ones[i] = 0xff;
            }
            bytes memory data = abi.encodePacked(
                harness.signatureIndexWord.selector,
                uint256(0x20 + pad),
                ones,
                SIGNATURE_LENGTH,
                signature,
                ones
            );
            (bool ok, bytes memory word) = address(harness).staticcall(data);
            assertTrue(ok);
            assertEq(abi.decode(word, (uint256)), 0xa5c37e19);
        }
    }
}
