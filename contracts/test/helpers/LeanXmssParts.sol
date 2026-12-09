// SPDX-License-Identifier: MIT
pragma solidity 0.8.38;

/// @title LeanXmssParts
/// @notice Two parts of `LeanXmss.verify` that have no hash in them, so a test can run them on any
///         input: the codeword check, and the address of a node of the path.
/// @dev This file is generated: edit `scripts/LeanXmssParts.sol.template` and run
///      `scripts/generate-verifier.py`, which writes `src/LeanXmss.sol` too. The script gives both
///      files the same text for these parts, so a mistake in the verifier is in this file as well.
///      A digest is a codeword about once in 130,000, and a signature has one leaf index, so
///      signatures alone reach few of the inputs that these parts take.
contract LeanXmssParts {
    /// @notice Whether `digest` is a codeword.
    function isCodeword(bytes18 digest) external pure returns (bool codeword) {
        assembly ("memory-safe") {
            /// Whether the digest, in the low 18 bytes of `digits`, is a codeword: its 72 digits of two
            /// bits sum to 147. The digits are summed in pairs, then per byte, then the bytes by a
            /// product, whose byte 14 has the sum of all of them. No sum depends on the byte order,
            /// and none reaches the next byte: a byte sums to 12 at most, 17 bytes to 204, and all 18 to 216.
            function isCodeword(digits) -> r {
                let x :=
                    add(
                        and(digits, 0x333333333333333333333333333333333333),
                        and(shr(2, digits), 0x333333333333333333333333333333333333)
                    )
                x := add(
                    and(x, 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f),
                    and(shr(4, x), 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f)
                )
                r := eq(byte(14, mul(x, 0x010101010101010101010101010101010101)), 147)
            }

            codeword := isCodeword(shr(112, digest))
        }
    }

    /// @notice What the path of the leaf index `leafIndex`, the first four bytes of a signature,
    ///         has at `level`, from 1 to 32: the 40-byte prefix of the input of its node
    ///         there (`first` ‖ `second` = `P ‖ ADRS^c`), and whether its node below is a right
    ///         child. Reverts at any other level.
    /// @dev The path of the leaf index zero has code of its own in the verifier, which takes
    ///      nothing but the level. So every signature at leaf 0 runs all of it, and it isn't here.
    function pathNode(bytes18 parameter, bytes4 leafIndex, uint256 level)
        external
        pure
        returns (bytes32 first, bytes8 second, bool right)
    {
        assembly ("memory-safe") {
            let le := shr(224, leafIndex)
            let e :=
                or(
                    or(shl(24, and(le, 0xff)), shl(8, and(le, 0xff00))),
                    or(and(shr(8, le), 0xff00), shr(24, le))
                )
            let idx192 := shl(192, e)
            first := or(parameter, 0x200000000)
            switch level
            case 1 {
                second := or(shl(224, 1), shr(1, idx192))
                right := iszero(iszero(and(e, 0x1)))
            }
            case 2 {
                second := or(shl(224, 2), shr(2, idx192))
                right := iszero(iszero(and(e, 0x2)))
            }
            case 3 {
                second := or(shl(224, 3), shr(3, idx192))
                right := iszero(iszero(and(e, 0x4)))
            }
            case 4 {
                second := or(shl(224, 4), shr(4, idx192))
                right := iszero(iszero(and(e, 0x8)))
            }
            case 5 {
                second := or(shl(224, 5), shr(5, idx192))
                right := iszero(iszero(and(e, 0x10)))
            }
            case 6 {
                second := or(shl(224, 6), shr(6, idx192))
                right := iszero(iszero(and(e, 0x20)))
            }
            case 7 {
                second := or(shl(224, 7), shr(7, idx192))
                right := iszero(iszero(and(e, 0x40)))
            }
            case 8 {
                second := or(shl(224, 8), shr(8, idx192))
                right := iszero(iszero(and(e, 0x80)))
            }
            case 9 {
                second := or(shl(224, 9), shr(9, idx192))
                right := iszero(iszero(and(e, 0x100)))
            }
            case 10 {
                second := or(shl(224, 10), shr(10, idx192))
                right := iszero(iszero(and(e, 0x200)))
            }
            case 11 {
                second := or(shl(224, 11), shr(11, idx192))
                right := iszero(iszero(and(e, 0x400)))
            }
            case 12 {
                second := or(shl(224, 12), shr(12, idx192))
                right := iszero(iszero(and(e, 0x800)))
            }
            case 13 {
                second := or(shl(224, 13), shr(13, idx192))
                right := iszero(iszero(and(e, 0x1000)))
            }
            case 14 {
                second := or(shl(224, 14), shr(14, idx192))
                right := iszero(iszero(and(e, 0x2000)))
            }
            case 15 {
                second := or(shl(224, 15), shr(15, idx192))
                right := iszero(iszero(and(e, 0x4000)))
            }
            case 16 {
                second := or(shl(224, 16), shr(16, idx192))
                right := iszero(iszero(and(e, 0x8000)))
            }
            case 17 {
                second := or(shl(224, 17), shr(17, idx192))
                right := iszero(iszero(and(e, 0x10000)))
            }
            case 18 {
                second := or(shl(224, 18), shr(18, idx192))
                right := iszero(iszero(and(e, 0x20000)))
            }
            case 19 {
                second := or(shl(224, 19), shr(19, idx192))
                right := iszero(iszero(and(e, 0x40000)))
            }
            case 20 {
                second := or(shl(224, 20), shr(20, idx192))
                right := iszero(iszero(and(e, 0x80000)))
            }
            case 21 {
                second := or(shl(224, 21), shr(21, idx192))
                right := iszero(iszero(and(e, 0x100000)))
            }
            case 22 {
                second := or(shl(224, 22), shr(22, idx192))
                right := iszero(iszero(and(e, 0x200000)))
            }
            case 23 {
                second := or(shl(224, 23), shr(23, idx192))
                right := iszero(iszero(and(e, 0x400000)))
            }
            case 24 {
                second := or(shl(224, 24), shr(24, idx192))
                right := iszero(iszero(and(e, 0x800000)))
            }
            case 25 {
                second := or(shl(224, 25), shr(25, idx192))
                right := iszero(iszero(and(e, 0x1000000)))
            }
            case 26 {
                second := or(shl(224, 26), shr(26, idx192))
                right := iszero(iszero(and(e, 0x2000000)))
            }
            case 27 {
                second := or(shl(224, 27), shr(27, idx192))
                right := iszero(iszero(and(e, 0x4000000)))
            }
            case 28 {
                second := or(shl(224, 28), shr(28, idx192))
                right := iszero(iszero(and(e, 0x8000000)))
            }
            case 29 {
                second := or(shl(224, 29), shr(29, idx192))
                right := iszero(iszero(and(e, 0x10000000)))
            }
            case 30 {
                second := or(shl(224, 30), shr(30, idx192))
                right := iszero(iszero(and(e, 0x20000000)))
            }
            case 31 {
                second := or(shl(224, 31), shr(31, idx192))
                right := iszero(iszero(and(e, 0x40000000)))
            }
            case 32 {
                second := shl(224, 32)
                right := iszero(iszero(and(e, 0x80000000)))
            }
            default { revert(0, 0) }
            second := shl(192, shr(192, second))
        }
    }
}
