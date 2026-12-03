// SPDX-License-Identifier: MIT
pragma solidity 0.8.38;

/// @title LeanXmssSysAsmModel
/// @notice What the leanXMSS verifier of ethereum/sys-asm, `src/common/leanxmss.eas`, computes
///         from the leaf index of a signature. It is written from that code and not from the
///         spec, to build signatures that the code would accept at a leaf where it doesn't
///         follow the spec.
/// @dev The code checks the index against a mask, `not_reserved`, and then uses it in three ways:
///
///      - The four index bytes go into the address of the bottom layer as they are in the
///        signature. So the digest, the chain steps and the leaf of the bottom layer have the
///        whole index, as in the spec.
///      - The bottom path takes `j` from the first two index bytes. The node of level `l` is a
///        right child when bit `l` of `j` is set, and its address has `j >> l` in its first two
///        index bytes. The other two index bytes stay as they are in the signature, at every
///        level. The spec shifts the four bytes as one number.
///      - The top layer always runs with the index bytes at zero. The spec gives it the index
///        of the bottom tree, which is the last two index bytes.
///
///      So the code follows the spec at a leaf of the first bottom tree, below 2^16, and its
///      mask rejects every other leaf.
library LeanXmssSysAsmModel {
    uint256 internal constant SIGNATURE_LENGTH = 2404;
    /// A layer of the signature: randomizer (16) ‖ 58 chain values (928) ‖ 16 siblings (256).
    uint256 internal constant LAYER_LENGTH = 1200;

    /// The types of the hashes, in the last byte of the first half of an address. A chain step
    /// has 32 times the position it leaves added to its type.
    uint8 private constant CHAIN = 1;
    uint8 private constant LEAF = 2;
    uint8 private constant TREE = 3;
    uint8 private constant DIGEST = 12;

    /// @notice Whether the code accepts the signature, with `mask` as its `not_reserved`. The
    ///         mask is over the four index bytes read as a big-endian number.
    function verify(uint32 mask, bytes32 publicKey, bytes32 message, bytes calldata signature)
        internal
        pure
        returns (bool)
    {
        if (signature.length != SIGNATURE_LENGTH) return false;
        if (uint32(bytes4(signature[:4])) & mask != 0) return false;
        (bool bottomValid,, bool topValid, bytes16 top) = roots(publicKey, message, signature);
        return bottomValid && topValid && top == bytes16(publicKey);
    }

    /// @notice The root that the code reaches in each layer and whether the layer's digest is a
    ///         codeword, without the check of the index and without stopping at a digest that
    ///         isn't a codeword.
    function roots(bytes32 publicKey, bytes32 message, bytes calldata signature)
        internal
        pure
        returns (bool bottomValid, bytes16 bottom, bool topValid, bytes16 top)
    {
        bytes16 parameter = bytes16(uint128(uint256(publicKey)));
        (bottomValid, bottom) = layerRoot(
            parameter,
            bytes4(signature[:4]),
            false,
            abi.encodePacked(message),
            signature[4:4 + LAYER_LENGTH]
        );
        (topValid, top) = layerRoot(
            parameter, bytes4(0), true, abi.encodePacked(bottom), signature[4 + LAYER_LENGTH:]
        );
    }

    /// The root that the layer `sig` reaches from `signed`, with `index` as the index bytes of
    /// the layer's key, and whether its digest is a codeword.
    function layerRoot(
        bytes16 parameter,
        bytes4 index,
        bool top,
        bytes memory signed,
        bytes calldata sig
    ) private pure returns (bool valid, bytes16 root) {
        bytes16 digest = hash(
            parameter, addressOf(index, 0, top, DIGEST), bytes.concat(signed, sig[:16])
        );
        valid = isCodeword(digest);
        bytes16 leaf = leafOf(parameter, index, top, digest, sig[16:944]);
        root = pathRoot(parameter, index, top, leaf, sig[944:]);
    }

    /// The leaf that the 58 chain values reach from the digits of the digest. Chain `i` has its
    /// digit in byte `i / 4` of the digest, at bits `2 * (i % 4)`. Its value is hashed from that
    /// position to the last one, and a step has the index of the chain after the value, as a
    /// 16-byte little-endian number.
    function leafOf(
        bytes16 parameter,
        bytes4 index,
        bool top,
        bytes16 digest,
        bytes calldata values
    ) private pure returns (bytes16) {
        bytes memory ends;
        for (uint256 i; i < 58; i++) {
            bytes16 value = bytes16(values[16 * i:]);
            uint256 digit = (uint8(digest[i / 4]) >> (2 * (i % 4))) & 3;
            for (uint256 position = digit; position < 3; position++) {
                bytes16 step = addressOf(index, 0, top, uint8(CHAIN + 32 * position));
                value = hash(parameter, step, bytes.concat(value, bytes16(bytes1(uint8(i)))));
            }
            ends = bytes.concat(ends, value);
        }
        return hash(parameter, addressOf(index, 0, top, LEAF), ends);
    }

    /// The root that a leaf and the 16 siblings reach. `j` is the index of the node on its
    /// level, from the first two index bytes, and the address of its parent keeps the other two.
    function pathRoot(
        bytes16 parameter,
        bytes4 index,
        bool top,
        bytes16 node,
        bytes calldata siblings
    ) private pure returns (bytes16) {
        uint256 j = uint8(index[0]) | (uint256(uint8(index[1])) << 8);
        for (uint256 level = 1; level <= 16; level++) {
            bytes16 sibling = bytes16(siblings[16 * (level - 1):]);
            bytes memory children =
                j & 1 == 0 ? bytes.concat(node, sibling) : bytes.concat(sibling, node);
            j >>= 1;
            bytes4 parent = bytes4(bytes1(uint8(j))) | (bytes4(bytes1(uint8(j >> 8))) >> 8)
                | (index & 0x0000ffff);
            node = hash(parameter, addressOf(parent, uint8(level), top, TREE), children);
        }
        return node;
    }

    /// A hash value: the first 16 bytes of the Keccak-256 of the parameter, the address and
    /// the input.
    function hash(bytes16 parameter, bytes16 address_, bytes memory input)
        private
        pure
        returns (bytes16)
    {
        return bytes16(keccak256(bytes.concat(parameter, address_, input)));
    }

    /// An address: the four index bytes, the level of a path node, a zero byte, the flag of the
    /// top layer, the type of the hash and eight zero bytes.
    function addressOf(bytes4 index, uint8 level, bool top, uint8 kind)
        private
        pure
        returns (bytes16)
    {
        return bytes16(
            abi.encodePacked(
                index, level, bytes1(0), top ? bytes1(0x80) : bytes1(0), kind, bytes8(0)
            )
        );
    }

    /// Whether a digest is a codeword: its 64 digits of two bits, read from it as a
    /// little-endian number, have the last 6 at zero and the others sum to 106.
    function isCodeword(bytes16 digest) private pure returns (bool) {
        uint256 sum;
        for (uint256 i; i < 64; i++) {
            uint256 digit = (uint8(digest[i / 4]) >> (2 * (i % 4))) & 3;
            if (i >= 58 && digit != 0) return false;
            sum += digit;
        }
        return sum == 106;
    }
}
