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

/// The vectors are leanVM's, whose leanXMSS is the spec, so these tests check the Solidity code
/// against the spec's own cases. Three tests also replay the cases of this repository that
/// sys-asm copies: the fixed ones, which are built here, the ones at the reserved leaves, which
/// leanVM signed, and the ones of the index check.
contract LeanXmssTest is Test {
    /// How many reserved leaves the cases at the reserved leaves draw under their second key,
    /// how many other keys they have, and how many reserved leaves each of those draws. They are
    /// `DRAWN_LEAVES`, `OTHER_KEYS` and `KEY_DRAWN_LEAVES` in the generator of `xmss/`.
    uint256 internal constant DRAWN_LEAVES = LeanXmssVectors.DRAWN_LEAVES;
    uint256 internal constant OTHER_KEYS = 6;
    uint256 internal constant KEY_DRAWN_LEAVES = 4;

    LeanXmssHarness internal harness;
    LeanXmssReferenceHarness internal referenceHarness;
    uint32 internal reservedLeaves;

    function setUp() public {
        harness = new LeanXmssHarness();
        referenceHarness = new LeanXmssReferenceHarness();
        reservedLeaves = LeanXmssVectors.reservedLeaves();
    }

    /// Every `verify` case that can be passed gives its expected result.
    function test_LeanVmVerifyVectors() public view {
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

    /// Every fixed `verify` case gives its expected result, at each of the three leaves that
    /// have them. These cases aren't leanVM's: `LeanXmssReferenceTest` builds them, and the tests
    /// of the verifier in sys-asm, which only verifies at the reserved leaves, replay their
    /// files as this test does. For each leaf it counts what those tests count: the cases, the
    /// ones that verify, and the ones of each kind, by the prefix of the name after `verify_`
    /// and the name of the leaf. `format.md`, next to the cases at leaf zero, says what each
    /// kind covers.
    function test_FixedVerifyVectors() public view {
        LeanXmssVectors.FixedLeaf[3] memory fixedAt = LeanXmssVectors.fixedLeaves(reservedLeaves);
        assertTrue(fixedAt[2].leaf != 0 && fixedAt[2].leaf != fixedAt[1].leaf);
        string[6] memory kinds =
            ["valid_", "last_chains_", "other_top_", "past_all_106_", "past_first_106_", "sum_"];
        uint8[6] memory expected = [4, 4, 2, 26, 24, 6];
        for (uint256 f; f < fixedAt.length; f++) {
            LeanXmssVectors.VerifyCase[] memory cases =
                LeanXmssVectors.loadVerify(LeanXmssVectors.fixedDir(fixedAt[f]));
            uint256[6] memory counted;
            uint256 valid;
            for (uint256 i; i < cases.length; i++) {
                LeanXmssVectors.VerifyCase memory c = cases[i];
                assertTrue(LeanXmssVectors.representable(c), c.name);
                assertEq(harness.signatureIndex(c.signature), fixedAt[f].leaf, c.name);
                checkBoth(c);
                if (c.expected) valid++;
                for (uint256 k; k < kinds.length; k++) {
                    string memory prefix = string.concat("verify_", fixedAt[f].name, "_", kinds[k]);
                    if (LeanXmssVectors.startsWith(c.name, prefix)) counted[k]++;
                }
            }
            assertEq(cases.length, 66, fixedAt[f].name);
            assertEq(valid, 9, fixedAt[f].name);
            for (uint256 k; k < kinds.length; k++) {
                assertEq(counted[k], expected[k], kinds[k]);
            }
        }
    }

    /// Every case at the reserved leaves and past them is a signature that verifies, which
    /// leanVM signed, at the leaf its name says. `format.md`, next to the cases, has the kinds.
    /// With `b` the number of bits of the index of a reserved leaf, the cases under the first
    /// two keys are `bit_<k>` and `all_but_bit_<k>` for each of the `b` bits, `last`,
    /// `past_bit_<k>` for each of the other bits, and `drawn_<i>`. The ones under each of the
    /// other keys are `key_<letter>_first`, `key_<letter>_last`, `key_<letter>_drawn_<i>` and
    /// `key_<letter>_past`.
    function test_ReservedLeafVerifyVectors() public view {
        uint256 bits;
        while (1 << bits < reservedLeaves) bits++;
        uint32 last = reservedLeaves - 1;
        uint256 checked;

        bytes32 firstKey = checkReserved("last", last, true);
        for (uint256 k; k < 32; k++) {
            uint32 bit = uint32(1 << k);
            if (k >= bits) {
                assertEq(checkReserved(numbered("past_bit_", k), bit, false), firstKey);
                checked++;
                continue;
            }
            assertEq(checkReserved(numbered("bit_", k), bit, true), firstKey);
            assertEq(checkReserved(numbered("all_but_bit_", k), last ^ bit, true), firstKey);
            checked += 2;
        }
        bytes32 secondKey;
        for (uint256 i; i < DRAWN_LEAVES; i++) {
            LeanXmssVectors.VerifyCase memory c = reservedCase(numbered("drawn_", i));
            assertLt(harness.signatureIndex(c.signature), reservedLeaves, c.name);
            if (i == 0) secondKey = bytes32(c.publicKey);
            assertEq(bytes32(c.publicKey), secondKey, c.name);
        }
        checked += 1 + DRAWN_LEAVES;

        assertTrue(firstKey != secondKey);
        for (uint256 key; key < OTHER_KEYS; key++) {
            string memory prefix =
                string.concat("key_", string(abi.encodePacked(bytes1(uint8(0x63 + key)))), "_");
            bytes32 publicKey = checkReserved(string.concat(prefix, "first"), 0, true);
            assertTrue(publicKey != firstKey && publicKey != secondKey, prefix);
            assertEq(checkReserved(string.concat(prefix, "last"), last, true), publicKey, prefix);
            for (uint256 i; i < KEY_DRAWN_LEAVES; i++) {
                LeanXmssVectors.VerifyCase memory c =
                    reservedCase(string.concat(prefix, numbered("drawn_", i)));
                uint32 leaf = harness.signatureIndex(c.signature);
                assertTrue(leaf != 0 && leaf < last, c.name);
                assertEq(bytes32(c.publicKey), publicKey, c.name);
            }
            LeanXmssVectors.VerifyCase memory past = reservedCase(string.concat(prefix, "past"));
            uint32 pastLeaf = harness.signatureIndex(past.signature);
            assertTrue(pastLeaf >= reservedLeaves && pastLeaf < 2 * reservedLeaves, past.name);
            assertEq(bytes32(past.publicKey), publicKey, past.name);
            checked += 3 + KEY_DRAWN_LEAVES;
        }

        LeanXmssVectors.VerifyCase[] memory cases =
            LeanXmssVectors.loadVerify(LeanXmssVectors.RESERVED);
        assertEq(cases.length, checked);
        for (uint256 i; i < cases.length; i++) {
            assertTrue(LeanXmssVectors.representable(cases[i]), cases[i].name);
            assertTrue(cases[i].expected, cases[i].name);
            checkBoth(cases[i]);
        }
    }

    /// Every case of the index check is rejected. The case of bit `k` is at the leaf with only
    /// that bit of its index set, for each bit of the last two index bytes. The verifier of
    /// sys-asm would accept it without one bit of its mask, as `LeanXmssWrapperTest` checks,
    /// and it doesn't follow the spec at those leaves.
    function test_IndexCheckVerifyVectors() public view {
        LeanXmssVectors.VerifyCase[] memory cases =
            LeanXmssVectors.loadVerify(LeanXmssVectors.INDEX_CHECK);
        assertEq(cases.length, 16);
        for (uint256 k = 16; k < 32; k++) {
            string memory dir = string.concat(
                LeanXmssVectors.INDEX_CHECK, "/", numbered("verify_index_check_bit_", k)
            );
            LeanXmssVectors.VerifyCase memory c = LeanXmssVectors.loadCase(dir);
            assertTrue(LeanXmssVectors.representable(c), c.name);
            assertEq(harness.signatureIndex(c.signature), 1 << k, c.name);
            assertFalse(c.expected, c.name);
            checkBoth(c);
        }
    }

    /// Checks that both verifiers give the output of a case.
    function checkBoth(LeanXmssVectors.VerifyCase memory c) internal view {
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
    }

    /// The case at the reserved leaves and past them whose name follows `verify_reserved_`.
    function reservedCase(string memory name)
        internal
        view
        returns (LeanXmssVectors.VerifyCase memory)
    {
        return LeanXmssVectors.loadCase(
            string.concat(LeanXmssVectors.RESERVED, "/verify_reserved_", name)
        );
    }

    /// Checks that the case of that name is at `leaf`, which is reserved or not as `reserved`
    /// says, and returns its public key.
    function checkReserved(string memory name, uint32 leaf, bool reserved)
        internal
        view
        returns (bytes32)
    {
        LeanXmssVectors.VerifyCase memory c = reservedCase(name);
        assertEq(harness.signatureIndex(c.signature), leaf, c.name);
        assertEq(leaf < reservedLeaves, reserved, c.name);
        return bytes32(c.publicKey);
    }

    function numbered(string memory prefix, uint256 number) internal pure returns (string memory) {
        return string.concat(prefix, vm.toString(number));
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
    function test_LeanVmSignatureIndexVectors() public view {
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
