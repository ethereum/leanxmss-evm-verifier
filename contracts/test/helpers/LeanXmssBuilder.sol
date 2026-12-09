// SPDX-License-Identifier: MIT
pragma solidity 0.8.38;

import {LeanXmssReference} from "./LeanXmssReference.sol";

/// Builds signatures without a secret key, for the fuzz tests, which need new ones on each run.
/// Because the message digest binds `pk.root`, a built signature starts from explicit chain starts
/// (`OneTimeKey`): the starts and siblings fix `root` first, then `search` finds a randomizer
/// whose digest under that `root` has the target digit sum, and `openSignature` emits each chain
/// at its digit.
///
/// What costs is the digest, which has to be a codeword: about one digest in 130,000 is one. The
/// search hashes one randomizer after another and sums the digits of each digest with masks, as
/// `src/LeanXmss.sol` does, which is about 150 gas a try.
library LeanXmssBuilder {
    uint256 internal constant N = 18;
    uint256 internal constant CHAINS = 72;
    uint256 internal constant HEIGHT = 32;
    uint256 internal constant KEY_LENGTH = 36;
    uint256 internal constant MESSAGE_LENGTH = 36;
    uint256 internal constant SIGNATURE_LENGTH = 1894;
    /// Where the parts of a signature start: the index, the randomizer, the 72 chain values and
    /// the 32 siblings.
    uint256 internal constant RANDOMIZER = 4;
    uint256 internal constant VALUES = 22;
    uint256 internal constant SIBLINGS = 1318;
    /// The sum of the digits of a codeword.
    uint256 internal constant TARGET_SUM = 147;

    /// A one-time key built from explicit chain starts, with all four positions of each chain and
    /// the resulting leaf hash precomputed.
    struct OneTimeKey {
        bytes18 parameter;
        uint32 leaf;
        bytes18[4][72] chains;
        bytes18 leafHash;
    }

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
    function randomizerOf(bytes memory signature) internal pure returns (bytes18 randomizer) {
        assembly ("memory-safe") {
            randomizer := shl(112, shr(112, mload(add(signature, 0x24))))
        }
    }

    /// The first 18 bytes of a 36-byte public key, which are its root.
    function rootOf(bytes memory key) internal pure returns (bytes18 root) {
        require(key.length == KEY_LENGTH, "bad key length");
        assembly ("memory-safe") {
            root := shl(112, shr(112, mload(add(key, 0x20))))
        }
    }

    /// The second 18 bytes of a 36-byte public key, which are its public parameter.
    function parameterOf(bytes memory key) internal pure returns (bytes18 parameter) {
        require(key.length == KEY_LENGTH, "bad key length");
        assembly ("memory-safe") {
            parameter := shl(112, shr(112, mload(add(key, 0x32))))
        }
    }

    /// The 36-byte public key with that root and that parameter.
    function keyOf(bytes18 root, bytes18 parameter) internal pure returns (bytes memory) {
        return bytes.concat(root, parameter);
    }

    /// A deterministic 36-byte message from `seed`.
    function messageOf(bytes32 seed) internal pure returns (bytes memory) {
        return bytes.concat(
            keccak256(abi.encode(seed, "message")), bytes4(keccak256(abi.encode(seed, "tail")))
        );
    }

    /// What the digest of a signature hashes (122 bytes):
    /// `R (18) ‖ P (18) ‖ root (18) ‖ FRAME (28) ‖ M (36) ‖ BE_32(e) (4)`.
    function digestInput(
        bytes18 randomizer,
        bytes18 parameter,
        bytes18 pkRoot,
        uint32 leaf,
        bytes memory message
    ) private pure returns (bytes memory) {
        require(message.length == MESSAGE_LENGTH, "bad message length");
        return
            bytes.concat(
                randomizer, parameter, pkRoot, LeanXmssReference.FRAME, message, bytes4(leaf)
            );
    }

    /// The first randomizer, of the ones that `seed` gives, for which the digest of a signature
    /// at `leaf` of `message` under `(pkRoot, parameter)` has digits that sum to `sum`. The
    /// randomizers are the first ten bytes of the seed and then an eight-byte counter.
    function search(
        bytes18 parameter,
        bytes18 pkRoot,
        uint32 leaf,
        bytes memory message,
        bytes32 seed,
        uint256 sum
    ) internal pure returns (bytes18 randomizer) {
        bytes memory input = digestInput(bytes18(0), parameter, pkRoot, leaf, message);
        bytes32 high = seed & bytes32(bytes10(type(uint80).max));
        assembly ("memory-safe") {
            // Bytes 0..18 of `input` hold the randomizer and bytes 18..32 hold the first 14 bytes
            // of `parameter`. Keep those 14 bytes in `paramHead` while updating the randomizer.
            let start := add(input, 0x20)
            let paramHead := and(mload(start), 0xffffffffffffffffffffffffffff)
            for { let counter := 0 } 1 { counter := add(counter, 1) } {
                randomizer := or(high, shl(112, counter))
                mstore(start, or(randomizer, paramHead))
                let digits := shr(112, keccak256(start, 122))
                // The digits are summed in pairs, then per byte, then the bytes by a product,
                // whose byte 14 has the sum of all of them.
                let x :=
                    add(
                        and(digits, 0x333333333333333333333333333333333333),
                        and(shr(2, digits), 0x333333333333333333333333333333333333)
                    )
                x := add(
                    and(x, 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f),
                    and(shr(4, x), 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f)
                )
                if eq(byte(14, mul(x, 0x010101010101010101010101010101010101)), sum) { break }
            }
        }
    }

    /// Fills the bytes of `data` from `from` up to `to` with the ones that `seed` gives.
    function fill(bytes memory data, uint256 from, uint256 to, bytes32 seed) internal pure {
        bytes32 word;
        for (uint256 i = from; i < to; i++) {
            if ((i - from) % 32 == 0) word = keccak256(abi.encode(seed, i));
            data[i] = word[(i - from) % 32];
        }
    }

    /// Builds a one-time key at `(parameter, leaf)` whose chain starts come from `seed`, walking
    /// every chain to position 3 and hashing the 72 chain ends into `leafHash`.
    function buildOneTime(bytes18 parameter, uint32 leaf, bytes32 seed)
        internal
        pure
        returns (OneTimeKey memory otk)
    {
        otk.parameter = parameter;
        otk.leaf = leaf;
        bytes memory ends = new bytes(CHAINS * N);
        for (uint256 i; i < CHAINS; i++) {
            bytes18 value = bytes18(keccak256(abi.encode(seed, "chain start", i)));
            otk.chains[i][0] = value;
            for (uint256 pos; pos < 3; pos++) {
                value = LeanXmssReference.th(
                    parameter,
                    LeanXmssReference.adrs(
                        LeanXmssReference.ADRS_CHAIN, leaf, uint32(i), uint32(pos)
                    ),
                    bytes.concat(value)
                );
                otk.chains[i][pos + 1] = value;
            }
            for (uint256 k; k < N; k++) {
                ends[i * N + k] = value[k];
            }
        }
        otk.leafHash = LeanXmssReference.th(
            parameter, LeanXmssReference.adrs(LeanXmssReference.ADRS_WOTS_PK, leaf, 0, 0), ends
        );
    }

    /// Builds a 576-byte sibling path from `seed`.
    function pathOf(bytes32 seed) internal pure returns (bytes memory path) {
        path = new bytes(HEIGHT * N);
        fill(path, 0, path.length, keccak256(abi.encode(seed, "path")));
    }

    /// Folds `path` (576 bytes) above `otk.leafHash` to get the reached 18-byte root.
    function foldPath(OneTimeKey memory otk, bytes memory path)
        internal
        pure
        returns (bytes18 node)
    {
        require(path.length == HEIGHT * N, "bad path length");
        node = otk.leafHash;
        for (uint256 level; level < HEIGHT; level++) {
            bytes18 sibling;
            uint256 offset = 0x20 + level * N;
            assembly ("memory-safe") {
                sibling := shl(112, shr(112, mload(add(path, offset))))
            }
            node = LeanXmssReference.parent(otk.parameter, otk.leaf, level, node, sibling);
        }
    }

    /// Opens `otk` at the digits of `digest` with `randomizer` and `path`, returning an
    /// 1894-byte signature.
    function openSignature(
        OneTimeKey memory otk,
        bytes18 randomizer,
        bytes18 digest,
        bytes memory path
    ) internal pure returns (bytes memory built) {
        require(path.length == HEIGHT * N, "bad path length");
        uint256[CHAINS] memory ds = LeanXmssReference.digits(digest);
        bytes memory values = new bytes(CHAINS * N);
        for (uint256 i; i < CHAINS; i++) {
            bytes18 value = otk.chains[i][ds[i]];
            for (uint256 k; k < N; k++) {
                values[i * N + k] = value[k];
            }
        }
        built = bytes.concat(indexOf(otk.leaf), randomizer, values, path);
    }

    /// The digest with those 72 digits, most significant first (FIPS 205 `base_2b`): digit `i` is
    /// in byte `i / 4` at bit offset `6 - 2 * (i % 4)`.
    function digestOf(uint8[72] memory digits) internal pure returns (bytes18) {
        bytes memory digest = new bytes(N);
        for (uint256 i; i < digits.length; i++) {
            digest[i / 4] |= bytes1(digits[i] << uint8(6 - 2 * (i % 4)));
        }
        return bytes18(digest);
    }

    /// The digit that step `k` of a walk over the 72 digits is at, in one of four orders: from
    /// the first digit, from the last one, and two that jump (`gcd(37, 72) == gcd(5, 72) == 1`).
    function placeOf(uint256 order, uint256 k) internal pure returns (uint256) {
        if (order == 0) return k;
        if (order == 1) return 71 - k;
        return order == 2 ? (37 * k + 11) % 72 : (5 * k) % 72;
    }
}
