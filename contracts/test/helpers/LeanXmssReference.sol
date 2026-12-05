// SPDX-License-Identifier: MIT
pragma solidity 0.8.38;

/// @title LeanXmssReference
/// @notice The leanXMSS verifier written with loops: one tree of height 32 over WOTS+C one-time
///         keys. `src/LeanXmss.sol` does the same with its loops unrolled, and the tests check
///         that the two agree.
/// @dev It follows the spec of leanVM at the release `bindings-v0.21.0` (`a40855fd`), and it was
///      read against it line by line: the note in `doc/lean_xmss/main.tex`, and
///      `Verification.verify` in `formal/Statement/LeanXmss.lean`. The functions have the names
///      and the order of the note, and each hash has its formula from the note above it.
///
///      It is written to be read next to the note, so it has no assembly and it builds every
///      hash input in new memory. It costs about 740k gas for a signature that verifies.
///
///      The public key is `root ‖ P`, 16 bytes each. A signature is
///      `LE_32(idx) ‖ ρ ‖ y_0 ‖ … ‖ y_63 ‖ π_0 ‖ … ‖ π_31`, which is 4 + 16 (1 + v + h) bytes: the
///      randomizer is at byte 4, the chain values are from 20, and the path is from 1044.
library LeanXmssReference {
    /// `v`: the chains of a one-time key, which have the positions 0 to 3.
    uint256 internal constant CHAINS = 64;
    /// `T`: the sum of the digits of a codeword.
    uint256 internal constant TARGET_SUM = 133;
    /// `h`: the height of the tree.
    uint256 internal constant HEIGHT = 32;
    uint256 internal constant SIGNATURE_LENGTH = 1556;

    /// @notice `Ver`: whether `signature` is a signature of `message` under `publicKey`. It
    ///         rejects unless the signature is 1556 bytes, the digest is a codeword and the path
    ///         reaches the root of the key.
    function verify(bytes32 publicKey, bytes32 message, bytes calldata signature)
        internal
        pure
        returns (bool)
    {
        if (signature.length != SIGNATURE_LENGTH) return false;
        (bool codeword, bytes16 reached) = root(publicKey, message, signature);
        return codeword && reached == bytes16(publicKey);
    }

    /// @notice `X = Tree.fold(idx, Ots.leaf(idx, m, ρ, y), π)`: the root that `signature` reaches
    ///         from `message`, under the public parameter of `publicKey`, and whether its digest
    ///         is a codeword.
    /// @dev The spec has no root for a digest that isn't a codeword. This one goes on with the
    ///      digits that the digest has. So a test can tell which of the two checks rejects a
    ///      signature, and it can build a signature that verifies from the root that it reaches.
    ///      It reads the first 1556 bytes of `signature`, and reverts if it is shorter.
    function root(bytes32 publicKey, bytes32 message, bytes calldata signature)
        internal
        pure
        returns (bool codeword, bytes16 reached)
    {
        bytes16 parameter = bytes16(publicKey << 128);
        uint256 index = leafIndex(signature);
        bytes16 leaf;
        (codeword, leaf) =
            otsLeaf(parameter, index, message, bytes16(signature[4:20]), signature[20:1044]);
        reached = fold(parameter, index, leaf, signature[1044:1556]);
    }

    /// @notice `idx`: the leaf index of a signature, which starts with `LE_32(idx)`.
    function leafIndex(bytes calldata signature) internal pure returns (uint32) {
        return uint32(fromLe(signature[0:4]));
    }

    /// `Ots.leaf(e, M, ρ, y)`: the leaf of the one-time key `e` that the chain values `y` reach
    /// from the digest of `M` and `ρ`, and whether that digest is a codeword.
    function otsLeaf(
        bytes16 parameter,
        uint256 e,
        bytes32 message,
        bytes16 randomizer,
        bytes calldata values
    ) internal pure returns (bool codeword, bytes16 leaf) {
        uint256[CHAINS] memory x = digits(messageDigest(parameter, e, message, randomizer));

        // D is a codeword when its v digits sum to T.
        uint256 sum;
        for (uint256 i; i < CHAINS; i++) {
            sum += x[i];
        }
        codeword = sum == TARGET_SUM;

        // X_{0,e} = Th(P, A_leaf(e), C_{0,3} ‖ … ‖ C_{v-1,3}), and A_leaf(e) = enc(2, 0, 0, e).
        leaf = th(parameter, enc(2, 0, 0, e), chainEnds(parameter, e, x, values));
    }

    /// `D = Th(P, A_msg(e), M ‖ ρ)`: the digest of the message `M` and the randomizer `ρ` for the
    /// one-time key `e`, and `A_msg(e) = enc(12, 0, 0, e)`.
    function messageDigest(bytes16 parameter, uint256 e, bytes32 message, bytes16 randomizer)
        internal
        pure
        returns (bytes16)
    {
        return th(parameter, enc(12, 0, 0, e), bytes.concat(message, randomizer));
    }

    /// The `v` digits of a digest: x_i = ⌊LE⁻¹(D) / 4^i⌋ mod 4.
    function digits(bytes16 digest) internal pure returns (uint256[CHAINS] memory x) {
        uint256 number = fromLe(bytes.concat(digest));
        for (uint256 i; i < CHAINS; i++) {
            x[i] = (number / 4 ** i) % 4;
        }
    }

    /// `C_{0,3} ‖ … ‖ C_{v-1,3}`: the ends of the chains of key `e`. `y_i` is the value of chain
    /// `i` at position `x_i`, and the walk goes from there to position 3.
    function chainEnds(
        bytes16 parameter,
        uint256 e,
        uint256[CHAINS] memory x,
        bytes calldata values
    ) internal pure returns (bytes memory ends) {
        for (uint256 i; i < CHAINS; i++) {
            bytes16 value = bytes16(values[16 * i:16 * i + 16]);
            // C_{i,μ+1} = Th(P, A_chain(e, μ), C_{i,μ} ‖ LE_128(i)), and
            // A_chain(e, μ) = enc(1, μ, 0, e).
            for (uint256 position = x[i]; position < 3; position++) {
                value = th(parameter, enc(1, position, 0, e), bytes.concat(value, le(i, 16)));
            }
            ends = bytes.concat(ends, value);
        }
    }

    /// `Tree.fold(e, X, π)`: the root that the leaf `X` of key `e` reaches with the path `π`,
    /// which has the sibling of each of its `h` levels.
    function fold(bytes16 parameter, uint256 e, bytes16 node, bytes calldata path)
        private
        pure
        returns (bytes16)
    {
        for (uint256 level; level < HEIGHT; level++) {
            node = parent(parameter, e, level, node, bytes16(path[16 * level:16 * level + 16]));
        }
        return node;
    }

    /// `V_{λ+1} = Th(P, A_node(λ + 1, ⌊e / 2^{λ+1}⌋), V_λ ‖ π_λ)`: the node above `V_λ`, the node
    /// at level `λ` of the path of key `e`, from its sibling `π_λ`. The two children are swapped
    /// when bit `λ` of `e` is one, and `A_node(λ, j) = enc(3, 0, λ, j)`.
    function parent(bytes16 parameter, uint256 e, uint256 level, bytes16 node, bytes16 sibling)
        internal
        pure
        returns (bytes16)
    {
        bool swapped = (e / 2 ** level) % 2 == 1;
        return th(
            parameter,
            enc(3, 0, level + 1, e / 2 ** (level + 1)),
            swapped ? bytes.concat(sibling, node) : bytes.concat(node, sibling)
        );
    }

    /// `Th(P, A, M) = H_0(P ‖ A ‖ M)`: the first 16 bytes of the Keccak-256 of the three.
    function th(bytes16 parameter, bytes16 addr, bytes memory payload)
        private
        pure
        returns (bytes16)
    {
        return bytes16(keccak256(bytes.concat(parameter, addr, payload)));
    }

    /// `enc(τ, μ, hi, lo) = LE_32(lo) ‖ LE_24(hi) ‖ LE_8(τ + 32 μ) ‖ 0^64`: the address of a hash,
    /// from its type `τ`, its chain step `μ` and its two fields.
    function enc(uint256 kind, uint256 step, uint256 hi, uint256 lo)
        private
        pure
        returns (bytes16)
    {
        return bytes16(bytes.concat(le(lo, 4), le(hi, 3), le(kind + 32 * step, 1), bytes8(0)));
    }

    /// `LE_r(z)`, for `r = 8 size`: the `size` low bytes of `z`, the lowest one first.
    function le(uint256 z, uint256 size) private pure returns (bytes memory encoded) {
        encoded = new bytes(size);
        for (uint256 i; i < size; i++) {
            encoded[i] = bytes1(uint8(z >> (8 * i)));
        }
    }

    /// `LE⁻¹`: the integer that `encoded` is the little-endian encoding of.
    function fromLe(bytes memory encoded) private pure returns (uint256 z) {
        for (uint256 i; i < encoded.length; i++) {
            z += uint256(uint8(encoded[i])) << (8 * i);
        }
    }
}
