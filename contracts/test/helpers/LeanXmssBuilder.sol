// SPDX-License-Identifier: MIT
pragma solidity 0.8.38;

/// Builds signatures without a secret key, for the fuzz tests, which need new ones on each run.
/// Verifying only recomputes a root, so the chain values and the siblings can be any bytes, and
/// the key gets the root that they reach, which the verifier with loops gives.
///
/// What costs is the digest, which has to be a codeword: about one digest in 140,000 is one. The
/// search hashes one randomizer after another and sums the digits of each digest with masks, as
/// `src/LeanXmss.sol` does, which is about 150 gas a try.
library LeanXmssBuilder {
    uint256 internal constant SIGNATURE_LENGTH = 1556;
    /// Where the parts of a signature start: the index, the randomizer, the 64 chain values and
    /// the 32 siblings.
    uint256 internal constant RANDOMIZER = 4;
    uint256 internal constant VALUES = 20;
    uint256 internal constant SIBLINGS = 1044;
    /// The sum of the digits of a codeword.
    uint256 internal constant TARGET_SUM = 133;

    /// The leaf index that a signature starts with, which is little-endian.
    function leafOf(bytes memory signature) internal pure returns (uint32 leaf) {
        for (uint256 i; i < 4; i++) {
            leaf |= uint32(uint8(signature[i])) << uint32(8 * i);
        }
    }

    /// The four bytes of a leaf index in a signature.
    function indexOf(uint32 leaf) internal pure returns (bytes4) {
        return bytes4((leaf << 24) | ((leaf & 0xff00) << 8) | ((leaf >> 8) & 0xff00) | (leaf >> 24));
    }

    /// The randomizer of a signature.
    function randomizerOf(bytes memory signature) internal pure returns (bytes16 randomizer) {
        assembly ("memory-safe") {
            randomizer := mload(add(signature, 0x24))
        }
    }

    /// The half of a key that is its public parameter, which is the second one.
    function parameterOf(bytes32 key) internal pure returns (bytes16) {
        return bytes16(key << 128);
    }

    /// The key with that root and that parameter.
    function keyOf(bytes16 root, bytes16 parameter) internal pure returns (bytes32) {
        return bytes32(root) | (bytes32(parameter) >> 128);
    }

    /// What the digest of a signature hashes: the parameter, the address of the digest at
    /// `leaf`, the message and the randomizer.
    function digestInput(bytes16 parameter, uint32 leaf, bytes32 message, bytes16 randomizer)
        private
        pure
        returns (bytes memory)
    {
        return abi.encodePacked(
            parameter, indexOf(leaf), bytes3(0), uint8(12), bytes8(0), message, randomizer
        );
    }

    /// The first randomizer, of the ones that `seed` gives, for which the digest of a signature
    /// at `leaf` of `message` has digits that sum to `sum`. The randomizers are the first eight
    /// bytes of the seed and then a counter.
    function search(bytes16 parameter, uint32 leaf, bytes32 message, bytes32 seed, uint256 sum)
        internal
        pure
        returns (bytes16 randomizer)
    {
        bytes memory input = digestInput(parameter, leaf, message, bytes16(0));
        bytes32 high = seed & bytes32(bytes8(type(uint64).max));
        assembly ("memory-safe") {
            // The randomizer is the last 16 bytes of the 80 that the digest hashes.
            let place := add(input, 0x60)
            for { let counter := 0 } 1 { counter := add(counter, 1) } {
                randomizer := or(high, shl(128, counter))
                mstore(place, randomizer)
                let digits := shr(128, keccak256(add(input, 0x20), 80))
                // The digits are summed in pairs, then per byte, then the bytes by a product,
                // whose byte 16 has the sum of all of them.
                let x :=
                    add(
                        and(digits, 0x33333333333333333333333333333333),
                        and(shr(2, digits), 0x33333333333333333333333333333333)
                    )
                x := add(
                    and(x, 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f),
                    and(shr(4, x), 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f)
                )
                if eq(byte(16, mul(x, 0x01010101010101010101010101010101)), sum) { break }
            }
        }
    }

    /// Fills the bytes of `signature` from `from` up to `to` with the ones that `seed` gives.
    function fill(bytes memory signature, uint256 from, uint256 to, bytes32 seed) internal pure {
        bytes32 word;
        for (uint256 i = from; i < to; i++) {
            if ((i - from) % 32 == 0) word = keccak256(abi.encode(seed, i));
            signature[i] = word[(i - from) % 32];
        }
    }

    /// A signature at `leaf` with that randomizer, and the chain values and the siblings that
    /// `seed` gives.
    function signatureAt(uint32 leaf, bytes16 randomizer, bytes32 seed)
        internal
        pure
        returns (bytes memory built)
    {
        built = bytes.concat(indexOf(leaf), randomizer, new bytes(SIGNATURE_LENGTH - VALUES));
        fill(built, VALUES, SIGNATURE_LENGTH, seed);
    }

    /// The digest with those 64 digits: digit `i` is bits `2i` and `2i + 1` of the digest as a
    /// little-endian number.
    function digestOf(uint8[64] memory digits) internal pure returns (bytes16) {
        bytes memory digest = new bytes(16);
        for (uint256 i; i < digits.length; i++) {
            digest[i / 4] |= bytes1(digits[i] << uint8(2 * (i % 4)));
        }
        return bytes16(digest);
    }

    /// The digit that step `k` of a walk over the 64 digits is at, in one of four orders: from
    /// the first digit, from the last one, and two that jump.
    function placeOf(uint256 order, uint256 k) internal pure returns (uint256) {
        if (order == 0) return k;
        if (order == 1) return 63 - k;
        return order == 2 ? (37 * k + 11) % 64 : (5 * k) % 64;
    }
}
