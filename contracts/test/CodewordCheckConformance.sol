// SPDX-License-Identifier: MIT
pragma solidity 0.8.38;

import {Test} from "forge-std/Test.sol";
import {LeanXmssBuilder} from "./helpers/LeanXmssBuilder.sol";
import {LeanXmssReferenceHarness} from "./helpers/LeanXmssHarnesses.sol";

/// What a codeword check has to pass, on any digest. A digest is a codeword about once in
/// 140,000, so signatures reach few of the digests that a check takes, and none with a sum far
/// from 133. The check under test is the one behind `isCodeword`, and the digits of a digest are
/// the ones that the verifier with loops reads.
abstract contract CodewordCheckConformance is Test {
    uint256 internal constant TARGET_SUM = LeanXmssBuilder.TARGET_SUM;

    /// The verifier with loops, which gives the digits of a digest.
    LeanXmssReferenceHarness internal loops;

    function setUp() public virtual {
        loops = new LeanXmssReferenceHarness();
    }

    /// Whether the check under test takes the digest for a codeword.
    function isCodeword(bytes16 digest) internal view virtual returns (bool);

    /// The digest with those 64 digits: digit `i` is bits `2i` and `2i + 1` of the digest as a
    /// little-endian number.
    function digestOf(uint8[64] memory digits) internal pure returns (bytes16) {
        bytes memory digest = new bytes(16);
        for (uint256 i; i < digits.length; i++) {
            digest[i / 4] |= bytes1(digits[i] << uint8(2 * (i % 4)));
        }
        return bytes16(digest);
    }

    /// Checks the digest with those digits, which has to be a codeword when its digits sum to
    /// 133 and only then. The verifier with loops has to read the same digits from it.
    function check(uint8[64] memory digits) internal view {
        bytes16 digest = digestOf(digits);
        uint256[64] memory read = loops.digits(digest);
        uint256 sum;
        for (uint256 i; i < digits.length; i++) {
            assertEq(read[i], digits[i]);
            sum += read[i];
        }
        assertEq(isCodeword(digest), sum == TARGET_SUM, vm.toString(digest));
    }

    /// The chain that step `k` of a walk over the 64 chains is at, in one of four orders: from
    /// the first chain, from the last one, and two that jump.
    function placeOf(uint256 order, uint256 k) internal pure returns (uint256) {
        if (order == 0) return k;
        if (order == 1) return 63 - k;
        return order == 2 ? (37 * k + 11) % 64 : (5 * k) % 64;
    }

    /// Digests of every sum from 0 to 192, in eight shapes each. The sum is put on the chains in
    /// one of the four orders of `placeOf`, either three at a time, so most digits are 3 or 0,
    /// or one at a time around the chains, so the digits are close to each other. A check that
    /// leaves a bit of the sum out, or that compares part of it, takes a sum other than 133 for
    /// a codeword, and no signature has a sum like 5 or 165.
    function test_EverySum() public view {
        for (uint256 sum; sum <= 192; sum++) {
            for (uint256 order; order < 4; order++) {
                uint8[64] memory filled;
                uint8[64] memory spread;
                for (uint256 k; k < sum; k++) {
                    filled[placeOf(order, k / 3)]++;
                    spread[placeOf(order, k % 64)]++;
                }
                check(filled);
                check(spread);
            }
        }
    }

    /// Each of the 64 digits at each of its four values in a digest that sums to 133, and then
    /// with that digit moved by one, which gives 132 and 134. So every bit of the digest counts
    /// for what it is worth. A digit alone in a digest of zeros sums to 3 at most, and says
    /// nothing about a place that the check leaves out.
    function test_EachDigitAtEachValue() public view {
        for (uint256 i; i < 64; i++) {
            for (uint8 value; value < 4; value++) {
                // The other chains get what is left, three at a time, from the chain after `i`.
                uint8[64] memory digits;
                digits[i] = value;
                uint256 left = TARGET_SUM - value;
                for (uint256 k = 1; left > 0; k++) {
                    uint8 take = left >= 3 ? 3 : uint8(left);
                    digits[(i + k) % 64] = take;
                    left -= take;
                }
                check(digits);
                assertTrue(isCodeword(digestOf(digits)));
                if (value < 3) {
                    digits[i] = value + 1;
                    assertFalse(isCodeword(digestOf(digits)));
                }
                if (value > 0) {
                    digits[i] = value - 1;
                    assertFalse(isCodeword(digestOf(digits)));
                }
            }
        }
    }

    /// The four digests with all their digits equal, which sum to 0, 64, 128 and 192.
    function test_EqualDigits() public view {
        for (uint8 value; value < 4; value++) {
            uint8[64] memory digits;
            for (uint256 i; i < digits.length; i++) {
                digits[i] = value;
            }
            check(digits);
            assertFalse(isCodeword(digestOf(digits)));
        }
    }

    /// Random digests, and random digests with some of their digits moved so that they sum to
    /// 133.
    function testFuzz_AnyDigest(bytes16 digest, uint256 seed) public view {
        uint256[64] memory read = loops.digits(digest);
        uint8[64] memory digits;
        uint256 sum;
        for (uint256 i; i < digits.length; i++) {
            digits[i] = uint8(read[i]);
            sum += read[i];
        }
        assertEq(digestOf(digits), digest);
        check(digits);
        for (uint256 k; sum != TARGET_SUM; k++) {
            uint256 i = uint256(keccak256(abi.encode(seed, k))) % 64;
            if (sum < TARGET_SUM && digits[i] < 3) (digits[i], sum) = (digits[i] + 1, sum + 1);
            if (sum > TARGET_SUM && digits[i] > 0) (digits[i], sum) = (digits[i] - 1, sum - 1);
        }
        check(digits);
        assertTrue(isCodeword(digestOf(digits)));
    }
}
