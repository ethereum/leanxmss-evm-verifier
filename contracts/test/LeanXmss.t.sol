// SPDX-License-Identifier: MIT
pragma solidity 0.8.38;

import {Test} from "forge-std/Test.sol";
import {LeanXmss} from "../src/LeanXmss.sol";
import {LeanXmssReference} from "./helpers/LeanXmssReference.sol";
import {LeanXmssVectors} from "./helpers/LeanXmssVectors.sol";

contract LeanXmssHarness {
    function verify(bytes32 publicKey, bytes32 message, bytes calldata signature)
        external
        pure
        returns (bool)
    {
        return LeanXmss.verify(publicKey, message, signature);
    }

    function signatureIndex(bytes calldata signature) external pure returns (uint32) {
        return LeanXmss.signatureIndex(signature);
    }
}

/// The verifier written with loops. `root` and `bottomRoot` let a test build a signature that
/// verifies, at any leaf index, without a secret key.
contract LeanXmssReferenceHarness {
    function verify(bytes32 publicKey, bytes32 message, bytes calldata signature)
        external
        pure
        returns (bool)
    {
        return LeanXmssReference.verify(publicKey, message, signature);
    }

    function root(bytes32 publicKey, bytes32 message, bytes calldata signature)
        external
        pure
        returns (bool, bytes16)
    {
        return LeanXmssReference.root(publicKey, message, signature);
    }

    function bottomRoot(bytes32 publicKey, bytes32 message, bytes calldata signature)
        external
        pure
        returns (bool, bytes16)
    {
        return LeanXmssReference.bottomRoot(publicKey, message, signature);
    }

    function roots(bytes32 publicKey, bytes32 message, bytes calldata signature)
        external
        pure
        returns (bool, bytes16, bool, bytes16)
    {
        return LeanXmssReference.roots(publicKey, message, signature);
    }
}

/// Calls `verify` from a function that has allocated memory, which `verify` works over.
contract LeanXmssMemoryHarness {
    /// Verifies after allocating `size` bytes, and reverts unless `verify` left them, the free
    /// memory pointer and the zero slot as they were.
    function verify(bytes32 publicKey, bytes32 message, bytes calldata signature, uint256 size)
        external
        pure
        returns (bool ok)
    {
        bytes memory allocated = new bytes(size);
        for (uint256 i; i < size; i++) {
            allocated[i] = bytes1(uint8(i * 31 + 7));
        }
        bytes32 contents = keccak256(allocated);
        bytes32 free;
        assembly {
            free := mload(0x40)
        }
        ok = LeanXmss.verify(publicKey, message, signature);
        bytes32 freeAfter;
        bytes32 zero;
        assembly {
            freeAfter := mload(0x40)
            zero := mload(0x60)
        }
        require(freeAfter == free && zero == 0);
        require(allocated.length == size && keccak256(allocated) == contents);
    }
}

/// The vectors are EthLib's, whose leanXMSS is the spec, so these tests check the Solidity code
/// against the spec's own cases. One test also replays the cases at leaf zero that are built here.
contract LeanXmssTest is Test {
    LeanXmssHarness internal harness;
    LeanXmssReferenceHarness internal referenceHarness;

    function setUp() public {
        harness = new LeanXmssHarness();
        referenceHarness = new LeanXmssReferenceHarness();
    }

    /// Every `verify` case that can be passed gives its expected result.
    function test_EthLibVerifyVectors() public view {
        LeanXmssVectors.VerifyCase[] memory cases = LeanXmssVectors.loadVerify();
        uint256 checked;
        uint256 valid;
        for (uint256 i; i < cases.length; i++) {
            LeanXmssVectors.VerifyCase memory c = cases[i];
            if (!LeanXmssVectors.representable(c)) continue;
            assertEq(
                harness.verify(bytes32(c.publicKey), bytes32(c.message), c.signature),
                c.expected,
                c.name
            );
            assertEq(
                referenceHarness.verify(bytes32(c.publicKey), bytes32(c.message), c.signature),
                c.expected,
                c.name
            );
            checked++;
            if (c.expected) valid++;
        }
        assertEq(checked, 38);
        assertEq(valid, 4);
    }

    /// Every `verify` case at leaf zero gives its expected result. These cases aren't EthLib's:
    /// `LeanXmssReferenceTest` builds them, and the tests of the verifier in sys-asm, which only
    /// verifies at leaf zero, replay their files as this test does. It counts what those tests
    /// count: the cases, the ones that verify, and the ones of each kind, by the prefix of the
    /// name after `verify_leaf0_`. `format.md`, next to the cases, says what each kind covers.
    function test_LeafZeroVerifyVectors() public view {
        LeanXmssVectors.VerifyCase[] memory cases = LeanXmssVectors.loadLeafZero();
        string[6] memory kinds =
            ["valid_", "last_chains_", "other_top_", "past_all_106_", "past_first_106_", "sum_"];
        uint8[6] memory expected = [4, 4, 2, 26, 24, 6];
        uint256[6] memory counted;
        uint256 valid;
        for (uint256 i; i < cases.length; i++) {
            LeanXmssVectors.VerifyCase memory c = cases[i];
            assertTrue(LeanXmssVectors.representable(c), c.name);
            assertEq(harness.signatureIndex(c.signature), 0, c.name);
            assertEq(
                harness.verify(bytes32(c.publicKey), bytes32(c.message), c.signature),
                c.expected,
                c.name
            );
            assertEq(
                referenceHarness.verify(bytes32(c.publicKey), bytes32(c.message), c.signature),
                c.expected,
                c.name
            );
            if (c.expected) valid++;
            for (uint256 k; k < kinds.length; k++) {
                string memory prefix = string.concat("verify_leaf0_", kinds[k]);
                if (LeanXmssVectors.startsWith(c.name, prefix)) counted[k]++;
            }
        }
        assertEq(cases.length, 66);
        assertEq(valid, 9);
        for (uint256 k; k < kinds.length; k++) {
            assertEq(counted[k], expected[k], kinds[k]);
        }
    }

    /// The cases `verify(bytes32, bytes32, bytes)` cannot take are exactly the two whose key or
    /// message is short, and both reject.
    function test_UnrepresentableVerifyVectorsReject() public view {
        LeanXmssVectors.VerifyCase[] memory cases = LeanXmssVectors.loadVerify();
        assertEq(cases.length, 40);
        uint256 excluded;
        for (uint256 i; i < cases.length; i++) {
            if (LeanXmssVectors.representable(cases[i])) continue;
            assertFalse(cases[i].expected, cases[i].name);
            assertTrue(
                LeanXmssVectors.eq(cases[i].name, "verify_short_public_key")
                    || LeanXmssVectors.eq(cases[i].name, "verify_short_message"),
                cases[i].name
            );
            excluded++;
        }
        assertEq(excluded, 2);
    }

    /// Every `signature_index` case gives its leaf index, or reverts without data when the
    /// signature is not 2404 bytes.
    function test_EthLibSignatureIndexVectors() public view {
        LeanXmssVectors.SignatureIndexCase[] memory cases = LeanXmssVectors.loadSignatureIndex();
        assertEq(cases.length, 8);
        uint256 rejected;
        for (uint256 i; i < cases.length; i++) {
            LeanXmssVectors.SignatureIndexCase memory c = cases[i];
            try harness.signatureIndex(c.signature) returns (uint32 index) {
                assertTrue(c.accepted, c.name);
                assertEq(index, c.index, c.name);
            } catch (bytes memory data) {
                assertFalse(c.accepted, c.name);
                assertEq(data.length, 0, c.name);
                rejected++;
            }
        }
        assertEq(rejected, 2);
    }
}
