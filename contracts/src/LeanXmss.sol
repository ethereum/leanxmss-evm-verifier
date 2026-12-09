// SPDX-License-Identifier: MIT
pragma solidity 0.8.38;

/// @title LeanXmss
/// @notice Verifier for leanXMSS: one tree of height 32 over WOTS+C one-time keys (72 chains of 4
///         positions, target sum 147), on Keccak-256 truncated to 18 bytes.
/// @dev This file is generated: edit `scripts/LeanXmss.sol.template` and run
///      `scripts/generate-verifier.py`. `test/helpers/LeanXmssReference.sol` is the same
///      verifier written with loops, which is easier to read against the spec.
///      The spec is leanVM's, at the release `bindings-v0.23.0-beta.2` (`f0e952ad`): the note in
///      `doc/lean_xmss/main.tex`, and its statement in `formal/Statement/LeanXmss.lean`.
///      Public key: root (18) ‖ public parameter P (18), 36 bytes. Message: 36 bytes.
///      Signature: leaf index (u32 LE) ‖ randomizer (18) ‖ 72 chain values (1296) ‖
///      32 siblings (576), 1894 bytes.
///      103 KECCAK256 calls.
library LeanXmss {
    uint256 internal constant KEY_LENGTH = 36;
    uint256 internal constant MESSAGE_LENGTH = 36;
    uint256 internal constant SIGNATURE_LENGTH = 1894;

    /// @notice Where the memory that `verify` works in ends. It starts at zero.
    /// @dev `verify` leaves what its caller allocated as it was. It copies what the caller has
    ///      below this address past the caller's memory and puts it back at the end, which
    ///      costs gas. So a caller that verifies before it allocates anything pays the least.
    uint256 internal constant MEMORY_END = 0x8aa;

    /// @notice The leaf index `signature` carries: its first four bytes, little-endian. It does
    ///         not verify the signature. Reverts for a signature of the wrong length.
    function signatureIndex(bytes calldata signature) internal pure returns (uint32 index) {
        if (signature.length != SIGNATURE_LENGTH) revert();
        assembly ("memory-safe") {
            let le := shr(224, calldataload(signature.offset))
            index := or(
                or(shl(24, and(le, 0xff)), shl(8, and(le, 0xff00))),
                or(and(shr(8, le), 0xff00), shr(24, le))
            )
        }
    }

    /// @notice Verify `signature` over `message` against `publicKey`, at the leaf index the
    ///         signature carries. False for a public key, message, or signature of the wrong
    ///         length.
    /// @dev The hashes are 4.8k of its gas, so the code is written to do little else: the chains
    ///      and the path levels are unrolled, and it works at fixed memory addresses.
    function verify(bytes calldata publicKey, bytes calldata message, bytes calldata signature)
        internal
        pure
        returns (bool ok)
    {
        if (
            publicKey.length != KEY_LENGTH || message.length != MESSAGE_LENGTH
                || signature.length != SIGNATURE_LENGTH
        ) return false;
        assembly {
            // Every tweakable hash input starts with 40 bytes `P ‖ ADRS^c`:
            // - Word 0 (`+0x00`, 32 bytes): `P (18) ‖ layer=0 (1) ‖ tree=0 (8) ‖ typ (1) ‖ keypair (4)`,
            //   so `typ` sits at bit 32 (0 = chain, 1 = leaf, 2 = tree) and `keypair = BE_32(e)` at
            //   bits 0..31 (0 for tree).
            // - Word 1 (`+0x20`, first 8 bytes): `BE_32(word2) ‖ BE_32(word3)`:
            //   - chain step: `BE_32(chain) ‖ BE_32(position)`
            //   - leaf:       `0 ‖ 0`
            //   - tree node:  `BE_32(level) ‖ BE_32(e >> level)`
            // A hash value is 18 bytes, kept in the high 18 bytes of a word.
            //
            // Memory, with every offset a constant:
            //   0      X: 122-byte digest input (`0x00..0x7a`, never reaches `0x80`); then the
            //          58-byte input of a chain step leaving position 2, and a 76-byte path node at
            //          an odd level.
            //   0x80   Y: the 58-byte input of a step leaving position 1, and a 76-byte path node
            //          at an even level.
            //   0xd0   Z: the 58-byte input of a step leaving position 0.
            //   0x120  The 1336-byte leaf input: word 0 at 0x120, 8 zero bytes at 0x140, then
            //          the 72 chain ends from 0x148.
            //   0x148  The signature after its leaf index, copied once inside `isCodeword`: the
            //          randomizer, the 72 chain values from 0x15a and the 32 siblings from
            //          0x66a, up to 0x8aa.
            // Fixed addresses aren't memory-safe as Solidity defines it, so the block isn't marked
            // as such. Before `isCodeword` only `0x00..0x7a` is written; once `isCodeword` passes,
            // caller memory from `0x80` to 0x8aa is saved and restored. `0x40` (free memory
            // pointer) and `0x60` (Solidity's zero slot) are always restored at the end.
            //
            // MSTORE writes an 18-byte value with the 14 bytes that follow it in its word, and the
            // layout is chosen so those land where they don't matter:
            // - Each chain step buffer holds `P ‖ ADRS^c` with its position fixed once; each step
            //   writes the chain byte with MSTORE8 at `+0x23` and `v` with MSTORE at `+0x28`,
            //   whose trailing 14 bytes land past the 58-byte hash length.
            // - A chain's end goes 18 bytes below where its value was (`BODY + 18*i` vs
            //   `VALUES + 18*i`), in order. The 32-byte MSTORE stops 4 bytes before chain `i + 1`
            //   and 4 bytes before 0x66a, so the leaf input ends up in place with no copy.
            // - A path node hashes from one buffer into the other, writing word 1 at `+0x20`
            //   (whose spilled bits at `+0x28..+0x2c` are overwritten by the left child), left at
            //   `+0x28`, and right at `+0x3a`.
            // The last sibling is read with the 14 bytes after 0x8aa, which no hash takes.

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

            /// Writes the 72 chain ends over the signature, from 0x148. `digits` holds the
            /// 18-byte digest in its low 144 bits, big-endian, so chain `i` (MSB-first `base_2b`)
            /// has its 2-bit digit at bit `142 - 2 * i`.
            ///
            /// A chain starts at its digit and ends at position 3, so it takes 3 minus the digit
            /// steps. The tests go from the most frequent digit to the least: 3, then 2, then 1
            /// or 0, and a chain falls through the steps it has left.
            function chainEnds(digits) {
                // A bit is set where the digit under it is 3.
                let threes := and(digits, shr(1, digits))
                // Chain 0.
                {
                    let v := mload(0x15a)
                    if iszero(and(threes, 0x400000000000000000000000000000000000)) {
                        if iszero(and(digits, 0x800000000000000000000000000000000000)) {
                            if iszero(and(digits, 0x400000000000000000000000000000000000)) {
                                mstore8(0xf3, 0)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 0)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 0)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x148, v)
                }
                // Chain 1.
                {
                    let v := mload(0x16c)
                    if iszero(and(threes, 0x100000000000000000000000000000000000)) {
                        if iszero(and(digits, 0x200000000000000000000000000000000000)) {
                            if iszero(and(digits, 0x100000000000000000000000000000000000)) {
                                mstore8(0xf3, 1)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 1)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 1)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x15a, v)
                }
                // Chain 2.
                {
                    let v := mload(0x17e)
                    if iszero(and(threes, 0x040000000000000000000000000000000000)) {
                        if iszero(and(digits, 0x080000000000000000000000000000000000)) {
                            if iszero(and(digits, 0x040000000000000000000000000000000000)) {
                                mstore8(0xf3, 2)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 2)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 2)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x16c, v)
                }
                // Chain 3.
                {
                    let v := mload(0x190)
                    if iszero(and(threes, 0x010000000000000000000000000000000000)) {
                        if iszero(and(digits, 0x020000000000000000000000000000000000)) {
                            if iszero(and(digits, 0x010000000000000000000000000000000000)) {
                                mstore8(0xf3, 3)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 3)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 3)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x17e, v)
                }
                // Chain 4.
                {
                    let v := mload(0x1a2)
                    if iszero(and(threes, 0x004000000000000000000000000000000000)) {
                        if iszero(and(digits, 0x008000000000000000000000000000000000)) {
                            if iszero(and(digits, 0x004000000000000000000000000000000000)) {
                                mstore8(0xf3, 4)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 4)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 4)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x190, v)
                }
                // Chain 5.
                {
                    let v := mload(0x1b4)
                    if iszero(and(threes, 0x001000000000000000000000000000000000)) {
                        if iszero(and(digits, 0x002000000000000000000000000000000000)) {
                            if iszero(and(digits, 0x001000000000000000000000000000000000)) {
                                mstore8(0xf3, 5)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 5)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 5)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x1a2, v)
                }
                // Chain 6.
                {
                    let v := mload(0x1c6)
                    if iszero(and(threes, 0x000400000000000000000000000000000000)) {
                        if iszero(and(digits, 0x000800000000000000000000000000000000)) {
                            if iszero(and(digits, 0x000400000000000000000000000000000000)) {
                                mstore8(0xf3, 6)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 6)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 6)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x1b4, v)
                }
                // Chain 7.
                {
                    let v := mload(0x1d8)
                    if iszero(and(threes, 0x000100000000000000000000000000000000)) {
                        if iszero(and(digits, 0x000200000000000000000000000000000000)) {
                            if iszero(and(digits, 0x000100000000000000000000000000000000)) {
                                mstore8(0xf3, 7)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 7)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 7)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x1c6, v)
                }
                // Chain 8.
                {
                    let v := mload(0x1ea)
                    if iszero(and(threes, 0x000040000000000000000000000000000000)) {
                        if iszero(and(digits, 0x000080000000000000000000000000000000)) {
                            if iszero(and(digits, 0x000040000000000000000000000000000000)) {
                                mstore8(0xf3, 8)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 8)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 8)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x1d8, v)
                }
                // Chain 9.
                {
                    let v := mload(0x1fc)
                    if iszero(and(threes, 0x000010000000000000000000000000000000)) {
                        if iszero(and(digits, 0x000020000000000000000000000000000000)) {
                            if iszero(and(digits, 0x000010000000000000000000000000000000)) {
                                mstore8(0xf3, 9)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 9)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 9)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x1ea, v)
                }
                // Chain 10.
                {
                    let v := mload(0x20e)
                    if iszero(and(threes, 0x000004000000000000000000000000000000)) {
                        if iszero(and(digits, 0x000008000000000000000000000000000000)) {
                            if iszero(and(digits, 0x000004000000000000000000000000000000)) {
                                mstore8(0xf3, 10)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 10)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 10)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x1fc, v)
                }
                // Chain 11.
                {
                    let v := mload(0x220)
                    if iszero(and(threes, 0x000001000000000000000000000000000000)) {
                        if iszero(and(digits, 0x000002000000000000000000000000000000)) {
                            if iszero(and(digits, 0x000001000000000000000000000000000000)) {
                                mstore8(0xf3, 11)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 11)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 11)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x20e, v)
                }
                // Chain 12.
                {
                    let v := mload(0x232)
                    if iszero(and(threes, 0x000000400000000000000000000000000000)) {
                        if iszero(and(digits, 0x000000800000000000000000000000000000)) {
                            if iszero(and(digits, 0x000000400000000000000000000000000000)) {
                                mstore8(0xf3, 12)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 12)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 12)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x220, v)
                }
                // Chain 13.
                {
                    let v := mload(0x244)
                    if iszero(and(threes, 0x000000100000000000000000000000000000)) {
                        if iszero(and(digits, 0x000000200000000000000000000000000000)) {
                            if iszero(and(digits, 0x000000100000000000000000000000000000)) {
                                mstore8(0xf3, 13)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 13)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 13)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x232, v)
                }
                // Chain 14.
                {
                    let v := mload(0x256)
                    if iszero(and(threes, 0x000000040000000000000000000000000000)) {
                        if iszero(and(digits, 0x000000080000000000000000000000000000)) {
                            if iszero(and(digits, 0x000000040000000000000000000000000000)) {
                                mstore8(0xf3, 14)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 14)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 14)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x244, v)
                }
                // Chain 15.
                {
                    let v := mload(0x268)
                    if iszero(and(threes, 0x000000010000000000000000000000000000)) {
                        if iszero(and(digits, 0x000000020000000000000000000000000000)) {
                            if iszero(and(digits, 0x000000010000000000000000000000000000)) {
                                mstore8(0xf3, 15)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 15)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 15)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x256, v)
                }
                // Chain 16.
                {
                    let v := mload(0x27a)
                    if iszero(and(threes, 0x000000004000000000000000000000000000)) {
                        if iszero(and(digits, 0x000000008000000000000000000000000000)) {
                            if iszero(and(digits, 0x000000004000000000000000000000000000)) {
                                mstore8(0xf3, 16)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 16)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 16)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x268, v)
                }
                // Chain 17.
                {
                    let v := mload(0x28c)
                    if iszero(and(threes, 0x000000001000000000000000000000000000)) {
                        if iszero(and(digits, 0x000000002000000000000000000000000000)) {
                            if iszero(and(digits, 0x000000001000000000000000000000000000)) {
                                mstore8(0xf3, 17)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 17)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 17)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x27a, v)
                }
                // Chain 18.
                {
                    let v := mload(0x29e)
                    if iszero(and(threes, 0x000000000400000000000000000000000000)) {
                        if iszero(and(digits, 0x000000000800000000000000000000000000)) {
                            if iszero(and(digits, 0x000000000400000000000000000000000000)) {
                                mstore8(0xf3, 18)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 18)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 18)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x28c, v)
                }
                // Chain 19.
                {
                    let v := mload(0x2b0)
                    if iszero(and(threes, 0x000000000100000000000000000000000000)) {
                        if iszero(and(digits, 0x000000000200000000000000000000000000)) {
                            if iszero(and(digits, 0x000000000100000000000000000000000000)) {
                                mstore8(0xf3, 19)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 19)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 19)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x29e, v)
                }
                // Chain 20.
                {
                    let v := mload(0x2c2)
                    if iszero(and(threes, 0x000000000040000000000000000000000000)) {
                        if iszero(and(digits, 0x000000000080000000000000000000000000)) {
                            if iszero(and(digits, 0x000000000040000000000000000000000000)) {
                                mstore8(0xf3, 20)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 20)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 20)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x2b0, v)
                }
                // Chain 21.
                {
                    let v := mload(0x2d4)
                    if iszero(and(threes, 0x000000000010000000000000000000000000)) {
                        if iszero(and(digits, 0x000000000020000000000000000000000000)) {
                            if iszero(and(digits, 0x000000000010000000000000000000000000)) {
                                mstore8(0xf3, 21)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 21)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 21)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x2c2, v)
                }
                // Chain 22.
                {
                    let v := mload(0x2e6)
                    if iszero(and(threes, 0x000000000004000000000000000000000000)) {
                        if iszero(and(digits, 0x000000000008000000000000000000000000)) {
                            if iszero(and(digits, 0x000000000004000000000000000000000000)) {
                                mstore8(0xf3, 22)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 22)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 22)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x2d4, v)
                }
                // Chain 23.
                {
                    let v := mload(0x2f8)
                    if iszero(and(threes, 0x000000000001000000000000000000000000)) {
                        if iszero(and(digits, 0x000000000002000000000000000000000000)) {
                            if iszero(and(digits, 0x000000000001000000000000000000000000)) {
                                mstore8(0xf3, 23)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 23)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 23)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x2e6, v)
                }
                // Chain 24.
                {
                    let v := mload(0x30a)
                    if iszero(and(threes, 0x000000000000400000000000000000000000)) {
                        if iszero(and(digits, 0x000000000000800000000000000000000000)) {
                            if iszero(and(digits, 0x000000000000400000000000000000000000)) {
                                mstore8(0xf3, 24)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 24)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 24)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x2f8, v)
                }
                // Chain 25.
                {
                    let v := mload(0x31c)
                    if iszero(and(threes, 0x000000000000100000000000000000000000)) {
                        if iszero(and(digits, 0x000000000000200000000000000000000000)) {
                            if iszero(and(digits, 0x000000000000100000000000000000000000)) {
                                mstore8(0xf3, 25)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 25)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 25)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x30a, v)
                }
                // Chain 26.
                {
                    let v := mload(0x32e)
                    if iszero(and(threes, 0x000000000000040000000000000000000000)) {
                        if iszero(and(digits, 0x000000000000080000000000000000000000)) {
                            if iszero(and(digits, 0x000000000000040000000000000000000000)) {
                                mstore8(0xf3, 26)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 26)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 26)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x31c, v)
                }
                // Chain 27.
                {
                    let v := mload(0x340)
                    if iszero(and(threes, 0x000000000000010000000000000000000000)) {
                        if iszero(and(digits, 0x000000000000020000000000000000000000)) {
                            if iszero(and(digits, 0x000000000000010000000000000000000000)) {
                                mstore8(0xf3, 27)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 27)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 27)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x32e, v)
                }
                // Chain 28.
                {
                    let v := mload(0x352)
                    if iszero(and(threes, 0x000000000000004000000000000000000000)) {
                        if iszero(and(digits, 0x000000000000008000000000000000000000)) {
                            if iszero(and(digits, 0x000000000000004000000000000000000000)) {
                                mstore8(0xf3, 28)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 28)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 28)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x340, v)
                }
                // Chain 29.
                {
                    let v := mload(0x364)
                    if iszero(and(threes, 0x000000000000001000000000000000000000)) {
                        if iszero(and(digits, 0x000000000000002000000000000000000000)) {
                            if iszero(and(digits, 0x000000000000001000000000000000000000)) {
                                mstore8(0xf3, 29)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 29)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 29)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x352, v)
                }
                // Chain 30.
                {
                    let v := mload(0x376)
                    if iszero(and(threes, 0x000000000000000400000000000000000000)) {
                        if iszero(and(digits, 0x000000000000000800000000000000000000)) {
                            if iszero(and(digits, 0x000000000000000400000000000000000000)) {
                                mstore8(0xf3, 30)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 30)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 30)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x364, v)
                }
                // Chain 31.
                {
                    let v := mload(0x388)
                    if iszero(and(threes, 0x000000000000000100000000000000000000)) {
                        if iszero(and(digits, 0x000000000000000200000000000000000000)) {
                            if iszero(and(digits, 0x000000000000000100000000000000000000)) {
                                mstore8(0xf3, 31)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 31)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 31)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x376, v)
                }
                // Chain 32.
                {
                    let v := mload(0x39a)
                    if iszero(and(threes, 0x000000000000000040000000000000000000)) {
                        if iszero(and(digits, 0x000000000000000080000000000000000000)) {
                            if iszero(and(digits, 0x000000000000000040000000000000000000)) {
                                mstore8(0xf3, 32)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 32)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 32)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x388, v)
                }
                // Chain 33.
                {
                    let v := mload(0x3ac)
                    if iszero(and(threes, 0x000000000000000010000000000000000000)) {
                        if iszero(and(digits, 0x000000000000000020000000000000000000)) {
                            if iszero(and(digits, 0x000000000000000010000000000000000000)) {
                                mstore8(0xf3, 33)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 33)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 33)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x39a, v)
                }
                // Chain 34.
                {
                    let v := mload(0x3be)
                    if iszero(and(threes, 0x000000000000000004000000000000000000)) {
                        if iszero(and(digits, 0x000000000000000008000000000000000000)) {
                            if iszero(and(digits, 0x000000000000000004000000000000000000)) {
                                mstore8(0xf3, 34)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 34)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 34)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x3ac, v)
                }
                // Chain 35.
                {
                    let v := mload(0x3d0)
                    if iszero(and(threes, 0x000000000000000001000000000000000000)) {
                        if iszero(and(digits, 0x000000000000000002000000000000000000)) {
                            if iszero(and(digits, 0x000000000000000001000000000000000000)) {
                                mstore8(0xf3, 35)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 35)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 35)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x3be, v)
                }
                // Chain 36.
                {
                    let v := mload(0x3e2)
                    if iszero(and(threes, 0x000000000000000000400000000000000000)) {
                        if iszero(and(digits, 0x000000000000000000800000000000000000)) {
                            if iszero(and(digits, 0x000000000000000000400000000000000000)) {
                                mstore8(0xf3, 36)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 36)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 36)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x3d0, v)
                }
                // Chain 37.
                {
                    let v := mload(0x3f4)
                    if iszero(and(threes, 0x000000000000000000100000000000000000)) {
                        if iszero(and(digits, 0x000000000000000000200000000000000000)) {
                            if iszero(and(digits, 0x000000000000000000100000000000000000)) {
                                mstore8(0xf3, 37)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 37)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 37)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x3e2, v)
                }
                // Chain 38.
                {
                    let v := mload(0x406)
                    if iszero(and(threes, 0x000000000000000000040000000000000000)) {
                        if iszero(and(digits, 0x000000000000000000080000000000000000)) {
                            if iszero(and(digits, 0x000000000000000000040000000000000000)) {
                                mstore8(0xf3, 38)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 38)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 38)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x3f4, v)
                }
                // Chain 39.
                {
                    let v := mload(0x418)
                    if iszero(and(threes, 0x000000000000000000010000000000000000)) {
                        if iszero(and(digits, 0x000000000000000000020000000000000000)) {
                            if iszero(and(digits, 0x000000000000000000010000000000000000)) {
                                mstore8(0xf3, 39)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 39)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 39)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x406, v)
                }
                // Chain 40.
                {
                    let v := mload(0x42a)
                    if iszero(and(threes, 0x000000000000000000004000000000000000)) {
                        if iszero(and(digits, 0x000000000000000000008000000000000000)) {
                            if iszero(and(digits, 0x000000000000000000004000000000000000)) {
                                mstore8(0xf3, 40)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 40)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 40)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x418, v)
                }
                // Chain 41.
                {
                    let v := mload(0x43c)
                    if iszero(and(threes, 0x000000000000000000001000000000000000)) {
                        if iszero(and(digits, 0x000000000000000000002000000000000000)) {
                            if iszero(and(digits, 0x000000000000000000001000000000000000)) {
                                mstore8(0xf3, 41)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 41)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 41)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x42a, v)
                }
                // Chain 42.
                {
                    let v := mload(0x44e)
                    if iszero(and(threes, 0x000000000000000000000400000000000000)) {
                        if iszero(and(digits, 0x000000000000000000000800000000000000)) {
                            if iszero(and(digits, 0x000000000000000000000400000000000000)) {
                                mstore8(0xf3, 42)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 42)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 42)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x43c, v)
                }
                // Chain 43.
                {
                    let v := mload(0x460)
                    if iszero(and(threes, 0x000000000000000000000100000000000000)) {
                        if iszero(and(digits, 0x000000000000000000000200000000000000)) {
                            if iszero(and(digits, 0x000000000000000000000100000000000000)) {
                                mstore8(0xf3, 43)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 43)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 43)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x44e, v)
                }
                // Chain 44.
                {
                    let v := mload(0x472)
                    if iszero(and(threes, 0x000000000000000000000040000000000000)) {
                        if iszero(and(digits, 0x000000000000000000000080000000000000)) {
                            if iszero(and(digits, 0x000000000000000000000040000000000000)) {
                                mstore8(0xf3, 44)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 44)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 44)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x460, v)
                }
                // Chain 45.
                {
                    let v := mload(0x484)
                    if iszero(and(threes, 0x000000000000000000000010000000000000)) {
                        if iszero(and(digits, 0x000000000000000000000020000000000000)) {
                            if iszero(and(digits, 0x000000000000000000000010000000000000)) {
                                mstore8(0xf3, 45)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 45)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 45)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x472, v)
                }
                // Chain 46.
                {
                    let v := mload(0x496)
                    if iszero(and(threes, 0x000000000000000000000004000000000000)) {
                        if iszero(and(digits, 0x000000000000000000000008000000000000)) {
                            if iszero(and(digits, 0x000000000000000000000004000000000000)) {
                                mstore8(0xf3, 46)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 46)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 46)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x484, v)
                }
                // Chain 47.
                {
                    let v := mload(0x4a8)
                    if iszero(and(threes, 0x000000000000000000000001000000000000)) {
                        if iszero(and(digits, 0x000000000000000000000002000000000000)) {
                            if iszero(and(digits, 0x000000000000000000000001000000000000)) {
                                mstore8(0xf3, 47)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 47)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 47)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x496, v)
                }
                // Chain 48.
                {
                    let v := mload(0x4ba)
                    if iszero(and(threes, 0x000000000000000000000000400000000000)) {
                        if iszero(and(digits, 0x000000000000000000000000800000000000)) {
                            if iszero(and(digits, 0x000000000000000000000000400000000000)) {
                                mstore8(0xf3, 48)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 48)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 48)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x4a8, v)
                }
                // Chain 49.
                {
                    let v := mload(0x4cc)
                    if iszero(and(threes, 0x000000000000000000000000100000000000)) {
                        if iszero(and(digits, 0x000000000000000000000000200000000000)) {
                            if iszero(and(digits, 0x000000000000000000000000100000000000)) {
                                mstore8(0xf3, 49)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 49)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 49)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x4ba, v)
                }
                // Chain 50.
                {
                    let v := mload(0x4de)
                    if iszero(and(threes, 0x000000000000000000000000040000000000)) {
                        if iszero(and(digits, 0x000000000000000000000000080000000000)) {
                            if iszero(and(digits, 0x000000000000000000000000040000000000)) {
                                mstore8(0xf3, 50)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 50)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 50)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x4cc, v)
                }
                // Chain 51.
                {
                    let v := mload(0x4f0)
                    if iszero(and(threes, 0x000000000000000000000000010000000000)) {
                        if iszero(and(digits, 0x000000000000000000000000020000000000)) {
                            if iszero(and(digits, 0x000000000000000000000000010000000000)) {
                                mstore8(0xf3, 51)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 51)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 51)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x4de, v)
                }
                // Chain 52.
                {
                    let v := mload(0x502)
                    if iszero(and(threes, 0x000000000000000000000000004000000000)) {
                        if iszero(and(digits, 0x000000000000000000000000008000000000)) {
                            if iszero(and(digits, 0x000000000000000000000000004000000000)) {
                                mstore8(0xf3, 52)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 52)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 52)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x4f0, v)
                }
                // Chain 53.
                {
                    let v := mload(0x514)
                    if iszero(and(threes, 0x000000000000000000000000001000000000)) {
                        if iszero(and(digits, 0x000000000000000000000000002000000000)) {
                            if iszero(and(digits, 0x000000000000000000000000001000000000)) {
                                mstore8(0xf3, 53)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 53)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 53)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x502, v)
                }
                // Chain 54.
                {
                    let v := mload(0x526)
                    if iszero(and(threes, 0x000000000000000000000000000400000000)) {
                        if iszero(and(digits, 0x000000000000000000000000000800000000)) {
                            if iszero(and(digits, 0x000000000000000000000000000400000000)) {
                                mstore8(0xf3, 54)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 54)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 54)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x514, v)
                }
                // Chain 55.
                {
                    let v := mload(0x538)
                    if iszero(and(threes, 0x000000000000000000000000000100000000)) {
                        if iszero(and(digits, 0x000000000000000000000000000200000000)) {
                            if iszero(and(digits, 0x000000000000000000000000000100000000)) {
                                mstore8(0xf3, 55)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 55)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 55)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x526, v)
                }
                // Chain 56.
                {
                    let v := mload(0x54a)
                    if iszero(and(threes, 0x000000000000000000000000000040000000)) {
                        if iszero(and(digits, 0x000000000000000000000000000080000000)) {
                            if iszero(and(digits, 0x000000000000000000000000000040000000)) {
                                mstore8(0xf3, 56)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 56)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 56)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x538, v)
                }
                // Chain 57.
                {
                    let v := mload(0x55c)
                    if iszero(and(threes, 0x000000000000000000000000000010000000)) {
                        if iszero(and(digits, 0x000000000000000000000000000020000000)) {
                            if iszero(and(digits, 0x000000000000000000000000000010000000)) {
                                mstore8(0xf3, 57)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 57)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 57)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x54a, v)
                }
                // Chain 58.
                {
                    let v := mload(0x56e)
                    if iszero(and(threes, 0x000000000000000000000000000004000000)) {
                        if iszero(and(digits, 0x000000000000000000000000000008000000)) {
                            if iszero(and(digits, 0x000000000000000000000000000004000000)) {
                                mstore8(0xf3, 58)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 58)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 58)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x55c, v)
                }
                // Chain 59.
                {
                    let v := mload(0x580)
                    if iszero(and(threes, 0x000000000000000000000000000001000000)) {
                        if iszero(and(digits, 0x000000000000000000000000000002000000)) {
                            if iszero(and(digits, 0x000000000000000000000000000001000000)) {
                                mstore8(0xf3, 59)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 59)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 59)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x56e, v)
                }
                // Chain 60.
                {
                    let v := mload(0x592)
                    if iszero(and(threes, 0x000000000000000000000000000000400000)) {
                        if iszero(and(digits, 0x000000000000000000000000000000800000)) {
                            if iszero(and(digits, 0x000000000000000000000000000000400000)) {
                                mstore8(0xf3, 60)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 60)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 60)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x580, v)
                }
                // Chain 61.
                {
                    let v := mload(0x5a4)
                    if iszero(and(threes, 0x000000000000000000000000000000100000)) {
                        if iszero(and(digits, 0x000000000000000000000000000000200000)) {
                            if iszero(and(digits, 0x000000000000000000000000000000100000)) {
                                mstore8(0xf3, 61)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 61)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 61)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x592, v)
                }
                // Chain 62.
                {
                    let v := mload(0x5b6)
                    if iszero(and(threes, 0x000000000000000000000000000000040000)) {
                        if iszero(and(digits, 0x000000000000000000000000000000080000)) {
                            if iszero(and(digits, 0x000000000000000000000000000000040000)) {
                                mstore8(0xf3, 62)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 62)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 62)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x5a4, v)
                }
                // Chain 63.
                {
                    let v := mload(0x5c8)
                    if iszero(and(threes, 0x000000000000000000000000000000010000)) {
                        if iszero(and(digits, 0x000000000000000000000000000000020000)) {
                            if iszero(and(digits, 0x000000000000000000000000000000010000)) {
                                mstore8(0xf3, 63)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 63)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 63)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x5b6, v)
                }
                // Chain 64.
                {
                    let v := mload(0x5da)
                    if iszero(and(threes, 0x000000000000000000000000000000004000)) {
                        if iszero(and(digits, 0x000000000000000000000000000000008000)) {
                            if iszero(and(digits, 0x000000000000000000000000000000004000)) {
                                mstore8(0xf3, 64)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 64)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 64)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x5c8, v)
                }
                // Chain 65.
                {
                    let v := mload(0x5ec)
                    if iszero(and(threes, 0x000000000000000000000000000000001000)) {
                        if iszero(and(digits, 0x000000000000000000000000000000002000)) {
                            if iszero(and(digits, 0x000000000000000000000000000000001000)) {
                                mstore8(0xf3, 65)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 65)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 65)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x5da, v)
                }
                // Chain 66.
                {
                    let v := mload(0x5fe)
                    if iszero(and(threes, 0x000000000000000000000000000000000400)) {
                        if iszero(and(digits, 0x000000000000000000000000000000000800)) {
                            if iszero(and(digits, 0x000000000000000000000000000000000400)) {
                                mstore8(0xf3, 66)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 66)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 66)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x5ec, v)
                }
                // Chain 67.
                {
                    let v := mload(0x610)
                    if iszero(and(threes, 0x000000000000000000000000000000000100)) {
                        if iszero(and(digits, 0x000000000000000000000000000000000200)) {
                            if iszero(and(digits, 0x000000000000000000000000000000000100)) {
                                mstore8(0xf3, 67)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 67)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 67)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x5fe, v)
                }
                // Chain 68.
                {
                    let v := mload(0x622)
                    if iszero(and(threes, 0x000000000000000000000000000000000040)) {
                        if iszero(and(digits, 0x000000000000000000000000000000000080)) {
                            if iszero(and(digits, 0x000000000000000000000000000000000040)) {
                                mstore8(0xf3, 68)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 68)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 68)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x610, v)
                }
                // Chain 69.
                {
                    let v := mload(0x634)
                    if iszero(and(threes, 0x000000000000000000000000000000000010)) {
                        if iszero(and(digits, 0x000000000000000000000000000000000020)) {
                            if iszero(and(digits, 0x000000000000000000000000000000000010)) {
                                mstore8(0xf3, 69)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 69)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 69)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x622, v)
                }
                // Chain 70.
                {
                    let v := mload(0x646)
                    if iszero(and(threes, 0x000000000000000000000000000000000004)) {
                        if iszero(and(digits, 0x000000000000000000000000000000000008)) {
                            if iszero(and(digits, 0x000000000000000000000000000000000004)) {
                                mstore8(0xf3, 70)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 70)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 70)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x634, v)
                }
                // Chain 71.
                {
                    let v := mload(0x658)
                    if iszero(and(threes, 0x000000000000000000000000000000000001)) {
                        if iszero(and(digits, 0x000000000000000000000000000000000002)) {
                            if iszero(and(digits, 0x000000000000000000000000000000000001)) {
                                mstore8(0xf3, 71)
                                mstore(0xf8, v)
                                v := keccak256(0xd0, 0x3a)
                            }
                            mstore8(0xa3, 71)
                            mstore(0xa8, v)
                            v := keccak256(0x80, 0x3a)
                        }
                        mstore8(0x23, 71)
                        mstore(0x28, v)
                        v := keccak256(0, 0x3a)
                    }
                    mstore(0x646, v)
                }
            }

            /// The root that `node` and the siblings at 0x66a reach. `tree` is word 0 of
            /// `P ‖ ADRS^c` with the tree type (`typ = 2`, `keypair = 0`), constant across all 32
            /// levels. `e` is the uint32 leaf index.
            function pathRoot(tree, e, node) -> root {
                mstore(0, tree)
                mstore(0x80, tree)
                let idx192 := shl(192, e)
                // Level 1.
                mstore(0x20, or(shl(224, 1), shr(1, idx192)))
                switch and(e, 0x1)
                case 0 {
                    mstore(0x28, node)
                    mstore(0x3a, mload(0x66a))
                }
                default {
                    mstore(0x28, mload(0x66a))
                    mstore(0x3a, node)
                }
                // Level 2.
                mstore(0xa0, or(shl(224, 2), shr(2, idx192)))
                switch and(e, 0x2)
                case 0 {
                    mstore(0xa8, keccak256(0, 0x4c))
                    mstore(0xba, mload(0x67c))
                }
                default {
                    mstore(0xa8, mload(0x67c))
                    mstore(0xba, keccak256(0, 0x4c))
                }
                // Level 3.
                mstore(0x20, or(shl(224, 3), shr(3, idx192)))
                switch and(e, 0x4)
                case 0 {
                    mstore(0x28, keccak256(0x80, 0x4c))
                    mstore(0x3a, mload(0x68e))
                }
                default {
                    mstore(0x28, mload(0x68e))
                    mstore(0x3a, keccak256(0x80, 0x4c))
                }
                // Level 4.
                mstore(0xa0, or(shl(224, 4), shr(4, idx192)))
                switch and(e, 0x8)
                case 0 {
                    mstore(0xa8, keccak256(0, 0x4c))
                    mstore(0xba, mload(0x6a0))
                }
                default {
                    mstore(0xa8, mload(0x6a0))
                    mstore(0xba, keccak256(0, 0x4c))
                }
                // Level 5.
                mstore(0x20, or(shl(224, 5), shr(5, idx192)))
                switch and(e, 0x10)
                case 0 {
                    mstore(0x28, keccak256(0x80, 0x4c))
                    mstore(0x3a, mload(0x6b2))
                }
                default {
                    mstore(0x28, mload(0x6b2))
                    mstore(0x3a, keccak256(0x80, 0x4c))
                }
                // Level 6.
                mstore(0xa0, or(shl(224, 6), shr(6, idx192)))
                switch and(e, 0x20)
                case 0 {
                    mstore(0xa8, keccak256(0, 0x4c))
                    mstore(0xba, mload(0x6c4))
                }
                default {
                    mstore(0xa8, mload(0x6c4))
                    mstore(0xba, keccak256(0, 0x4c))
                }
                // Level 7.
                mstore(0x20, or(shl(224, 7), shr(7, idx192)))
                switch and(e, 0x40)
                case 0 {
                    mstore(0x28, keccak256(0x80, 0x4c))
                    mstore(0x3a, mload(0x6d6))
                }
                default {
                    mstore(0x28, mload(0x6d6))
                    mstore(0x3a, keccak256(0x80, 0x4c))
                }
                // Level 8.
                mstore(0xa0, or(shl(224, 8), shr(8, idx192)))
                switch and(e, 0x80)
                case 0 {
                    mstore(0xa8, keccak256(0, 0x4c))
                    mstore(0xba, mload(0x6e8))
                }
                default {
                    mstore(0xa8, mload(0x6e8))
                    mstore(0xba, keccak256(0, 0x4c))
                }
                // Level 9.
                mstore(0x20, or(shl(224, 9), shr(9, idx192)))
                switch and(e, 0x100)
                case 0 {
                    mstore(0x28, keccak256(0x80, 0x4c))
                    mstore(0x3a, mload(0x6fa))
                }
                default {
                    mstore(0x28, mload(0x6fa))
                    mstore(0x3a, keccak256(0x80, 0x4c))
                }
                // Level 10.
                mstore(0xa0, or(shl(224, 10), shr(10, idx192)))
                switch and(e, 0x200)
                case 0 {
                    mstore(0xa8, keccak256(0, 0x4c))
                    mstore(0xba, mload(0x70c))
                }
                default {
                    mstore(0xa8, mload(0x70c))
                    mstore(0xba, keccak256(0, 0x4c))
                }
                // Level 11.
                mstore(0x20, or(shl(224, 11), shr(11, idx192)))
                switch and(e, 0x400)
                case 0 {
                    mstore(0x28, keccak256(0x80, 0x4c))
                    mstore(0x3a, mload(0x71e))
                }
                default {
                    mstore(0x28, mload(0x71e))
                    mstore(0x3a, keccak256(0x80, 0x4c))
                }
                // Level 12.
                mstore(0xa0, or(shl(224, 12), shr(12, idx192)))
                switch and(e, 0x800)
                case 0 {
                    mstore(0xa8, keccak256(0, 0x4c))
                    mstore(0xba, mload(0x730))
                }
                default {
                    mstore(0xa8, mload(0x730))
                    mstore(0xba, keccak256(0, 0x4c))
                }
                // Level 13.
                mstore(0x20, or(shl(224, 13), shr(13, idx192)))
                switch and(e, 0x1000)
                case 0 {
                    mstore(0x28, keccak256(0x80, 0x4c))
                    mstore(0x3a, mload(0x742))
                }
                default {
                    mstore(0x28, mload(0x742))
                    mstore(0x3a, keccak256(0x80, 0x4c))
                }
                // Level 14.
                mstore(0xa0, or(shl(224, 14), shr(14, idx192)))
                switch and(e, 0x2000)
                case 0 {
                    mstore(0xa8, keccak256(0, 0x4c))
                    mstore(0xba, mload(0x754))
                }
                default {
                    mstore(0xa8, mload(0x754))
                    mstore(0xba, keccak256(0, 0x4c))
                }
                // Level 15.
                mstore(0x20, or(shl(224, 15), shr(15, idx192)))
                switch and(e, 0x4000)
                case 0 {
                    mstore(0x28, keccak256(0x80, 0x4c))
                    mstore(0x3a, mload(0x766))
                }
                default {
                    mstore(0x28, mload(0x766))
                    mstore(0x3a, keccak256(0x80, 0x4c))
                }
                // Level 16.
                mstore(0xa0, or(shl(224, 16), shr(16, idx192)))
                switch and(e, 0x8000)
                case 0 {
                    mstore(0xa8, keccak256(0, 0x4c))
                    mstore(0xba, mload(0x778))
                }
                default {
                    mstore(0xa8, mload(0x778))
                    mstore(0xba, keccak256(0, 0x4c))
                }
                // Level 17.
                mstore(0x20, or(shl(224, 17), shr(17, idx192)))
                switch and(e, 0x10000)
                case 0 {
                    mstore(0x28, keccak256(0x80, 0x4c))
                    mstore(0x3a, mload(0x78a))
                }
                default {
                    mstore(0x28, mload(0x78a))
                    mstore(0x3a, keccak256(0x80, 0x4c))
                }
                // Level 18.
                mstore(0xa0, or(shl(224, 18), shr(18, idx192)))
                switch and(e, 0x20000)
                case 0 {
                    mstore(0xa8, keccak256(0, 0x4c))
                    mstore(0xba, mload(0x79c))
                }
                default {
                    mstore(0xa8, mload(0x79c))
                    mstore(0xba, keccak256(0, 0x4c))
                }
                // Level 19.
                mstore(0x20, or(shl(224, 19), shr(19, idx192)))
                switch and(e, 0x40000)
                case 0 {
                    mstore(0x28, keccak256(0x80, 0x4c))
                    mstore(0x3a, mload(0x7ae))
                }
                default {
                    mstore(0x28, mload(0x7ae))
                    mstore(0x3a, keccak256(0x80, 0x4c))
                }
                // Level 20.
                mstore(0xa0, or(shl(224, 20), shr(20, idx192)))
                switch and(e, 0x80000)
                case 0 {
                    mstore(0xa8, keccak256(0, 0x4c))
                    mstore(0xba, mload(0x7c0))
                }
                default {
                    mstore(0xa8, mload(0x7c0))
                    mstore(0xba, keccak256(0, 0x4c))
                }
                // Level 21.
                mstore(0x20, or(shl(224, 21), shr(21, idx192)))
                switch and(e, 0x100000)
                case 0 {
                    mstore(0x28, keccak256(0x80, 0x4c))
                    mstore(0x3a, mload(0x7d2))
                }
                default {
                    mstore(0x28, mload(0x7d2))
                    mstore(0x3a, keccak256(0x80, 0x4c))
                }
                // Level 22.
                mstore(0xa0, or(shl(224, 22), shr(22, idx192)))
                switch and(e, 0x200000)
                case 0 {
                    mstore(0xa8, keccak256(0, 0x4c))
                    mstore(0xba, mload(0x7e4))
                }
                default {
                    mstore(0xa8, mload(0x7e4))
                    mstore(0xba, keccak256(0, 0x4c))
                }
                // Level 23.
                mstore(0x20, or(shl(224, 23), shr(23, idx192)))
                switch and(e, 0x400000)
                case 0 {
                    mstore(0x28, keccak256(0x80, 0x4c))
                    mstore(0x3a, mload(0x7f6))
                }
                default {
                    mstore(0x28, mload(0x7f6))
                    mstore(0x3a, keccak256(0x80, 0x4c))
                }
                // Level 24.
                mstore(0xa0, or(shl(224, 24), shr(24, idx192)))
                switch and(e, 0x800000)
                case 0 {
                    mstore(0xa8, keccak256(0, 0x4c))
                    mstore(0xba, mload(0x808))
                }
                default {
                    mstore(0xa8, mload(0x808))
                    mstore(0xba, keccak256(0, 0x4c))
                }
                // Level 25.
                mstore(0x20, or(shl(224, 25), shr(25, idx192)))
                switch and(e, 0x1000000)
                case 0 {
                    mstore(0x28, keccak256(0x80, 0x4c))
                    mstore(0x3a, mload(0x81a))
                }
                default {
                    mstore(0x28, mload(0x81a))
                    mstore(0x3a, keccak256(0x80, 0x4c))
                }
                // Level 26.
                mstore(0xa0, or(shl(224, 26), shr(26, idx192)))
                switch and(e, 0x2000000)
                case 0 {
                    mstore(0xa8, keccak256(0, 0x4c))
                    mstore(0xba, mload(0x82c))
                }
                default {
                    mstore(0xa8, mload(0x82c))
                    mstore(0xba, keccak256(0, 0x4c))
                }
                // Level 27.
                mstore(0x20, or(shl(224, 27), shr(27, idx192)))
                switch and(e, 0x4000000)
                case 0 {
                    mstore(0x28, keccak256(0x80, 0x4c))
                    mstore(0x3a, mload(0x83e))
                }
                default {
                    mstore(0x28, mload(0x83e))
                    mstore(0x3a, keccak256(0x80, 0x4c))
                }
                // Level 28.
                mstore(0xa0, or(shl(224, 28), shr(28, idx192)))
                switch and(e, 0x8000000)
                case 0 {
                    mstore(0xa8, keccak256(0, 0x4c))
                    mstore(0xba, mload(0x850))
                }
                default {
                    mstore(0xa8, mload(0x850))
                    mstore(0xba, keccak256(0, 0x4c))
                }
                // Level 29.
                mstore(0x20, or(shl(224, 29), shr(29, idx192)))
                switch and(e, 0x10000000)
                case 0 {
                    mstore(0x28, keccak256(0x80, 0x4c))
                    mstore(0x3a, mload(0x862))
                }
                default {
                    mstore(0x28, mload(0x862))
                    mstore(0x3a, keccak256(0x80, 0x4c))
                }
                // Level 30.
                mstore(0xa0, or(shl(224, 30), shr(30, idx192)))
                switch and(e, 0x20000000)
                case 0 {
                    mstore(0xa8, keccak256(0, 0x4c))
                    mstore(0xba, mload(0x874))
                }
                default {
                    mstore(0xa8, mload(0x874))
                    mstore(0xba, keccak256(0, 0x4c))
                }
                // Level 31.
                mstore(0x20, or(shl(224, 31), shr(31, idx192)))
                switch and(e, 0x40000000)
                case 0 {
                    mstore(0x28, keccak256(0x80, 0x4c))
                    mstore(0x3a, mload(0x886))
                }
                default {
                    mstore(0x28, mload(0x886))
                    mstore(0x3a, keccak256(0x80, 0x4c))
                }
                // Level 32.
                mstore(0xa0, shl(224, 32))
                switch and(e, 0x80000000)
                case 0 {
                    mstore(0xa8, keccak256(0, 0x4c))
                    mstore(0xba, mload(0x898))
                }
                default {
                    mstore(0xa8, mload(0x898))
                    mstore(0xba, keccak256(0, 0x4c))
                }
                root := keccak256(0x80, 0x4c)
            }

            /// `pathRoot` for a leaf index of zero, which is the one of a proof of possession:
            /// every node is a left child with `tree_index` zero, so only the level byte changes.
            function pathRootAtZero(tree, node) -> root {
                mstore(0, tree)
                mstore(0x20, 0)
                mstore(0x80, tree)
                mstore(0xa0, 0)
                // Level 1.
                mstore8(0x23, 1)
                mstore(0x28, node)
                mstore(0x3a, mload(0x66a))
                // Level 2.
                mstore8(0xa3, 2)
                mstore(0xa8, keccak256(0, 0x4c))
                mstore(0xba, mload(0x67c))
                // Level 3.
                mstore8(0x23, 3)
                mstore(0x28, keccak256(0x80, 0x4c))
                mstore(0x3a, mload(0x68e))
                // Level 4.
                mstore8(0xa3, 4)
                mstore(0xa8, keccak256(0, 0x4c))
                mstore(0xba, mload(0x6a0))
                // Level 5.
                mstore8(0x23, 5)
                mstore(0x28, keccak256(0x80, 0x4c))
                mstore(0x3a, mload(0x6b2))
                // Level 6.
                mstore8(0xa3, 6)
                mstore(0xa8, keccak256(0, 0x4c))
                mstore(0xba, mload(0x6c4))
                // Level 7.
                mstore8(0x23, 7)
                mstore(0x28, keccak256(0x80, 0x4c))
                mstore(0x3a, mload(0x6d6))
                // Level 8.
                mstore8(0xa3, 8)
                mstore(0xa8, keccak256(0, 0x4c))
                mstore(0xba, mload(0x6e8))
                // Level 9.
                mstore8(0x23, 9)
                mstore(0x28, keccak256(0x80, 0x4c))
                mstore(0x3a, mload(0x6fa))
                // Level 10.
                mstore8(0xa3, 10)
                mstore(0xa8, keccak256(0, 0x4c))
                mstore(0xba, mload(0x70c))
                // Level 11.
                mstore8(0x23, 11)
                mstore(0x28, keccak256(0x80, 0x4c))
                mstore(0x3a, mload(0x71e))
                // Level 12.
                mstore8(0xa3, 12)
                mstore(0xa8, keccak256(0, 0x4c))
                mstore(0xba, mload(0x730))
                // Level 13.
                mstore8(0x23, 13)
                mstore(0x28, keccak256(0x80, 0x4c))
                mstore(0x3a, mload(0x742))
                // Level 14.
                mstore8(0xa3, 14)
                mstore(0xa8, keccak256(0, 0x4c))
                mstore(0xba, mload(0x754))
                // Level 15.
                mstore8(0x23, 15)
                mstore(0x28, keccak256(0x80, 0x4c))
                mstore(0x3a, mload(0x766))
                // Level 16.
                mstore8(0xa3, 16)
                mstore(0xa8, keccak256(0, 0x4c))
                mstore(0xba, mload(0x778))
                // Level 17.
                mstore8(0x23, 17)
                mstore(0x28, keccak256(0x80, 0x4c))
                mstore(0x3a, mload(0x78a))
                // Level 18.
                mstore8(0xa3, 18)
                mstore(0xa8, keccak256(0, 0x4c))
                mstore(0xba, mload(0x79c))
                // Level 19.
                mstore8(0x23, 19)
                mstore(0x28, keccak256(0x80, 0x4c))
                mstore(0x3a, mload(0x7ae))
                // Level 20.
                mstore8(0xa3, 20)
                mstore(0xa8, keccak256(0, 0x4c))
                mstore(0xba, mload(0x7c0))
                // Level 21.
                mstore8(0x23, 21)
                mstore(0x28, keccak256(0x80, 0x4c))
                mstore(0x3a, mload(0x7d2))
                // Level 22.
                mstore8(0xa3, 22)
                mstore(0xa8, keccak256(0, 0x4c))
                mstore(0xba, mload(0x7e4))
                // Level 23.
                mstore8(0x23, 23)
                mstore(0x28, keccak256(0x80, 0x4c))
                mstore(0x3a, mload(0x7f6))
                // Level 24.
                mstore8(0xa3, 24)
                mstore(0xa8, keccak256(0, 0x4c))
                mstore(0xba, mload(0x808))
                // Level 25.
                mstore8(0x23, 25)
                mstore(0x28, keccak256(0x80, 0x4c))
                mstore(0x3a, mload(0x81a))
                // Level 26.
                mstore8(0xa3, 26)
                mstore(0xa8, keccak256(0, 0x4c))
                mstore(0xba, mload(0x82c))
                // Level 27.
                mstore8(0x23, 27)
                mstore(0x28, keccak256(0x80, 0x4c))
                mstore(0x3a, mload(0x83e))
                // Level 28.
                mstore8(0xa3, 28)
                mstore(0xa8, keccak256(0, 0x4c))
                mstore(0xba, mload(0x850))
                // Level 29.
                mstore8(0x23, 29)
                mstore(0x28, keccak256(0x80, 0x4c))
                mstore(0x3a, mload(0x862))
                // Level 30.
                mstore8(0xa3, 30)
                mstore(0xa8, keccak256(0, 0x4c))
                mstore(0xba, mload(0x874))
                // Level 31.
                mstore8(0x23, 31)
                mstore(0x28, keccak256(0x80, 0x4c))
                mstore(0x3a, mload(0x886))
                // Level 32.
                mstore8(0xa3, 32)
                mstore(0xa8, keccak256(0, 0x4c))
                mstore(0xba, mload(0x898))
                root := keccak256(0x80, 0x4c)
            }

            let free := mload(0x40)
            let pk := publicKey.offset
            let pkRoot := calldataload(pk)
            // `publicKey[4:36]` puts `P` (bytes 18..36) in the low 18 bytes, so `shl(112, ...)`
            // left-aligns `P` and clears the low 14 bytes without reading past `publicKey`.
            let param := shl(112, calldataload(add(pk, 4)))
            let sig := signature.offset
            let le := shr(224, calldataload(sig))
            let e :=
                or(
                    or(shl(24, and(le, 0xff)), shl(8, and(le, 0xff00))),
                    or(and(shr(8, le), 0xff00), shr(24, le))
                )

            // 122-byte digest input at `0x00..0x7a`:
            // `R (18) ‖ P (18) ‖ root (18) ‖ FRAME (28) ‖ M (36) ‖ BE_32(e) (4)`.
            mstore(0, calldataload(add(sig, 4)))
            mstore(0x12, param)
            mstore(0x24, pkRoot)
            mstore(0x36, 0x001a6c65616e584d53533a6e31383a6833323a77347637325431343700000000)
            let m := message.offset
            mstore(0x52, calldataload(m))
            mstore(0x5a, or(shl(32, calldataload(add(m, 4))), e))
            let digits := shr(112, keccak256(0, 0x7a))

            if isCodeword(digits) {
                let saved := free
                if gt(free, 0x80) {
                    if lt(saved, 0x8aa) { saved := 0x8aa }
                    mcopy(saved, 0x80, 0x82a)
                }

                // Zero `0x140..0x148` before copying the signature body to 0x148.
                mstore(0x140, 0)
                calldatacopy(0x148, add(sig, 4), 1890)

                let pChain := or(param, e)
                mstore(0, pChain)
                mstore(0x20, 0x0000000000000002000000000000000000000000000000000000000000000000)
                mstore(0x80, pChain)
                mstore(0xa0, 0x0000000000000001000000000000000000000000000000000000000000000000)
                mstore(0xd0, pChain)
                mstore(0xf0, 0)
                mstore(0x120, or(pChain, 0x100000000))

                chainEnds(digits)
                let leaf := keccak256(0x120, 0x538)

                let tree := or(param, 0x200000000)
                let root
                switch e
                case 0 { root := pathRootAtZero(tree, leaf) }
                default { root := pathRoot(tree, e, leaf) }
                ok := iszero(shr(112, xor(root, pkRoot)))

                if gt(free, 0x80) { mcopy(0x80, saved, 0x82a) }
            }

            mstore(0x40, free)
            mstore(0x60, 0)
        }
    }
}
