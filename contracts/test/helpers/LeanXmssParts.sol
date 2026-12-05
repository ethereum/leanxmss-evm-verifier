// SPDX-License-Identifier: MIT
pragma solidity 0.8.38;

/// @title LeanXmssParts
/// @notice Two parts of `LeanXmss.verify` that have no hash in them, so a test can run them on any
///         input: the codeword check, and the address of a node of the path.
/// @dev This file is generated: edit `scripts/LeanXmssParts.sol.template` and run
///      `scripts/generate-verifier.py`, which writes `src/LeanXmss.sol` too. The script gives both
///      files the same text for these parts, so a mistake in the verifier is in this file as well.
///      A digest is a codeword about once in 140,000, and a signature has one leaf index, so
///      signatures alone reach few of the inputs that these parts take.
contract LeanXmssParts {
    /// @notice Whether `digest` is a codeword.
    function isCodeword(bytes16 digest) external pure returns (bool codeword) {
        assembly ("memory-safe") {
            /// Whether the digest, in the low half of `digits`, is a codeword: its 64 digits of two
            /// bits sum to 133. The digits are summed in pairs, then per byte, then the bytes by a
            /// product, whose byte 16 has the sum of all of them. No sum depends on the byte order,
            /// and none reaches the next byte: a byte sums to 12 at most, and the 16 bytes to 192.
            function isCodeword(digits) -> r {
                let x :=
                    add(
                        and(digits, 0x33333333333333333333333333333333),
                        and(shr(2, digits), 0x33333333333333333333333333333333)
                    )
                x := add(
                    and(x, 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f),
                    and(shr(4, x), 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f)
                )
                r := eq(byte(16, mul(x, 0x01010101010101010101010101010101)), 133)
            }

            codeword := isCodeword(shr(128, digest))
        }
    }

    /// @notice What the path of the leaf index `leafIndex`, the first four bytes of a signature,
    ///         has at `level`, from 1 to 32: the first word of the input of its node there,
    ///         `P ‖ A`, and whether its node below is a right child. Reverts at any other level.
    /// @dev The path of the leaf index zero has code of its own in the verifier, which takes
    ///      nothing but the level. So every signature at leaf 0 runs all of it, and it isn't here.
    function pathNode(bytes16 parameter, bytes4 leafIndex, uint256 level)
        external
        pure
        returns (bytes32 first, bool right)
    {
        assembly ("memory-safe") {
            let tree := or(parameter, 0x30000000000000000)
            let index := and(shr(128, leafIndex), 0xffffffff000000000000000000000000)
            index := or(index, 0x0000000000ffffff0000000000000000)
            switch level
            case 1 {
                let high := and(shr(1, index), 0x7f7f7f7f000000000000000000000000)
                let low := and(shl(15, index), 0x80808000010000000000000000000000)
                first := or(tree, or(high, low))
                right := iszero(iszero(and(index, 0x01000000000000000000000000000000)))
            }
            case 2 {
                let high := and(shr(2, index), 0x3f3f3f3f000000000000000000000000)
                let low := and(shl(14, index), 0xc0c0c000020000000000000000000000)
                first := or(tree, or(high, low))
                right := iszero(iszero(and(index, 0x02000000000000000000000000000000)))
            }
            case 3 {
                let high := and(shr(3, index), 0x1f1f1f1f000000000000000000000000)
                let low := and(shl(13, index), 0xe0e0e000030000000000000000000000)
                first := or(tree, or(high, low))
                right := iszero(iszero(and(index, 0x04000000000000000000000000000000)))
            }
            case 4 {
                let high := and(shr(4, index), 0x0f0f0f0f000000000000000000000000)
                let low := and(shl(12, index), 0xf0f0f000040000000000000000000000)
                first := or(tree, or(high, low))
                right := iszero(iszero(and(index, 0x08000000000000000000000000000000)))
            }
            case 5 {
                let high := and(shr(5, index), 0x07070707000000000000000000000000)
                let low := and(shl(11, index), 0xf8f8f800050000000000000000000000)
                first := or(tree, or(high, low))
                right := iszero(iszero(and(index, 0x10000000000000000000000000000000)))
            }
            case 6 {
                let high := and(shr(6, index), 0x03030303000000000000000000000000)
                let low := and(shl(10, index), 0xfcfcfc00060000000000000000000000)
                first := or(tree, or(high, low))
                right := iszero(iszero(and(index, 0x20000000000000000000000000000000)))
            }
            case 7 {
                let high := and(shr(7, index), 0x01010101000000000000000000000000)
                let low := and(shl(9, index), 0xfefefe00070000000000000000000000)
                first := or(tree, or(high, low))
                right := iszero(iszero(and(index, 0x40000000000000000000000000000000)))
            }
            case 8 {
                first := or(tree, and(shl(8, index), 0xffffff00080000000000000000000000))
                right := iszero(iszero(and(index, 0x80000000000000000000000000000000)))
            }
            case 9 {
                let high := and(shl(7, index), 0x7f7f7f00000000000000000000000000)
                let low := and(shl(23, index), 0x80800000090000000000000000000000)
                first := or(tree, or(high, low))
                right := iszero(iszero(and(index, 0x00010000000000000000000000000000)))
            }
            case 10 {
                let high := and(shl(6, index), 0x3f3f3f00000000000000000000000000)
                let low := and(shl(22, index), 0xc0c000000a0000000000000000000000)
                first := or(tree, or(high, low))
                right := iszero(iszero(and(index, 0x00020000000000000000000000000000)))
            }
            case 11 {
                let high := and(shl(5, index), 0x1f1f1f00000000000000000000000000)
                let low := and(shl(21, index), 0xe0e000000b0000000000000000000000)
                first := or(tree, or(high, low))
                right := iszero(iszero(and(index, 0x00040000000000000000000000000000)))
            }
            case 12 {
                let high := and(shl(4, index), 0x0f0f0f00000000000000000000000000)
                let low := and(shl(20, index), 0xf0f000000c0000000000000000000000)
                first := or(tree, or(high, low))
                right := iszero(iszero(and(index, 0x00080000000000000000000000000000)))
            }
            case 13 {
                let high := and(shl(3, index), 0x07070700000000000000000000000000)
                let low := and(shl(19, index), 0xf8f800000d0000000000000000000000)
                first := or(tree, or(high, low))
                right := iszero(iszero(and(index, 0x00100000000000000000000000000000)))
            }
            case 14 {
                let high := and(shl(2, index), 0x03030300000000000000000000000000)
                let low := and(shl(18, index), 0xfcfc00000e0000000000000000000000)
                first := or(tree, or(high, low))
                right := iszero(iszero(and(index, 0x00200000000000000000000000000000)))
            }
            case 15 {
                let high := and(shl(1, index), 0x01010100000000000000000000000000)
                let low := and(shl(17, index), 0xfefe00000f0000000000000000000000)
                first := or(tree, or(high, low))
                right := iszero(iszero(and(index, 0x00400000000000000000000000000000)))
            }
            case 16 {
                first := or(tree, and(shl(16, index), 0xffff0000100000000000000000000000))
                right := iszero(iszero(and(index, 0x00800000000000000000000000000000)))
            }
            case 17 {
                let high := and(shl(15, index), 0x7f7f0000110000000000000000000000)
                let low := and(shl(31, index), 0x80000000000000000000000000000000)
                first := or(tree, or(high, low))
                right := iszero(iszero(and(index, 0x00000100000000000000000000000000)))
            }
            case 18 {
                let high := and(shl(14, index), 0x3f3f0000120000000000000000000000)
                let low := and(shl(30, index), 0xc0000000000000000000000000000000)
                first := or(tree, or(high, low))
                right := iszero(iszero(and(index, 0x00000200000000000000000000000000)))
            }
            case 19 {
                let high := and(shl(13, index), 0x1f1f0000130000000000000000000000)
                let low := and(shl(29, index), 0xe0000000000000000000000000000000)
                first := or(tree, or(high, low))
                right := iszero(iszero(and(index, 0x00000400000000000000000000000000)))
            }
            case 20 {
                let high := and(shl(12, index), 0x0f0f0000140000000000000000000000)
                let low := and(shl(28, index), 0xf0000000000000000000000000000000)
                first := or(tree, or(high, low))
                right := iszero(iszero(and(index, 0x00000800000000000000000000000000)))
            }
            case 21 {
                let high := and(shl(11, index), 0x07070000150000000000000000000000)
                let low := and(shl(27, index), 0xf8000000000000000000000000000000)
                first := or(tree, or(high, low))
                right := iszero(iszero(and(index, 0x00001000000000000000000000000000)))
            }
            case 22 {
                let high := and(shl(10, index), 0x03030000160000000000000000000000)
                let low := and(shl(26, index), 0xfc000000000000000000000000000000)
                first := or(tree, or(high, low))
                right := iszero(iszero(and(index, 0x00002000000000000000000000000000)))
            }
            case 23 {
                let high := and(shl(9, index), 0x01010000170000000000000000000000)
                let low := and(shl(25, index), 0xfe000000000000000000000000000000)
                first := or(tree, or(high, low))
                right := iszero(iszero(and(index, 0x00004000000000000000000000000000)))
            }
            case 24 {
                first := or(tree, and(shl(24, index), 0xff000000180000000000000000000000))
                right := iszero(iszero(and(index, 0x00008000000000000000000000000000)))
            }
            case 25 {
                first := or(tree, and(shl(23, index), 0x7f000000190000000000000000000000))
                right := iszero(iszero(and(index, 0x00000001000000000000000000000000)))
            }
            case 26 {
                first := or(tree, and(shl(22, index), 0x3f0000001a0000000000000000000000))
                right := iszero(iszero(and(index, 0x00000002000000000000000000000000)))
            }
            case 27 {
                first := or(tree, and(shl(21, index), 0x1f0000001b0000000000000000000000))
                right := iszero(iszero(and(index, 0x00000004000000000000000000000000)))
            }
            case 28 {
                first := or(tree, and(shl(20, index), 0x0f0000001c0000000000000000000000))
                right := iszero(iszero(and(index, 0x00000008000000000000000000000000)))
            }
            case 29 {
                first := or(tree, and(shl(19, index), 0x070000001d0000000000000000000000))
                right := iszero(iszero(and(index, 0x00000010000000000000000000000000)))
            }
            case 30 {
                first := or(tree, and(shl(18, index), 0x030000001e0000000000000000000000))
                right := iszero(iszero(and(index, 0x00000020000000000000000000000000)))
            }
            case 31 {
                first := or(tree, and(shl(17, index), 0x010000001f0000000000000000000000))
                right := iszero(iszero(and(index, 0x00000040000000000000000000000000)))
            }
            case 32 {
                first := or(tree, 0x00000000200000000000000000000000)
                right := iszero(iszero(and(index, 0x00000080000000000000000000000000)))
            }
            default { revert(0, 0) }
        }
    }
}
