// SPDX-License-Identifier: MIT
pragma solidity 0.8.38;

/// @title LeanXmssReference
/// @notice The leanXMSS verifier written with loops: one tree of height 32 over WOTS+C one-time
///         keys. `src/LeanXmss.sol` does the same with its loops unrolled, and the tests check
///         that the two agree.
/// @dev It follows the spec of leanVM at the release `bindings-v0.23.0-beta.2` (`f0e952ad`), and
///      it was read against it line by line: the note in `doc/lean_xmss/main.tex`, and
///      `Verification.verify` in `formal/Statement/LeanXmss.lean`. The functions have the names
///      and the order of the note, and each hash has its formula from the note above it.
///
///      It is written to be read next to the note, so it has no assembly and it builds every
///      hash input in new memory. Verification makes 103 `KECCAK256` calls (112 permutations)
///      and costs about 240k gas for a signature that verifies.
///
///      The public key is `root ‖ P`, 18 bytes each (36 bytes). The message `M` is 36 bytes. A
///      signature is `LE_32(e) ‖ R ‖ y_0 ‖ … ‖ y_71 ‖ π_0 ‖ … ‖ π_31`, which is
///      4 + 18 (1 + v + h) = 1894 bytes: the randomizer is at byte 4, the chain values are from
///      22, and the path is from 1318.
library LeanXmssReference {
    /// `n`: the length of a hash value, in bytes.
    uint256 internal constant N = 18;
    /// `v`: the chains of a one-time key, which have the positions 0 to 3.
    uint256 internal constant CHAINS = 72;
    /// `T`: the sum of the digits of a codeword.
    uint256 internal constant TARGET_SUM = 147;
    /// `h`: the height of the tree.
    uint256 internal constant HEIGHT = 32;
    uint256 internal constant KEY_LENGTH = 36;
    uint256 internal constant MESSAGE_LENGTH = 36;
    uint256 internal constant SIGNATURE_LENGTH = 1894;

    /// FIPS 205 compressed address types: chain step, one-time public key, tree node.
    uint8 internal constant ADRS_CHAIN = 0;
    uint8 internal constant ADRS_WOTS_PK = 1;
    uint8 internal constant ADRS_TREE = 2;

    /// `BE_8(0) ‖ BE_8(26) ‖ ctx`: the 28-byte prefix of the framed message `M'`, where `ctx` is
    /// the 26 ASCII bytes `leanXMSS:n18:h32:w4v72T147`.
    bytes28 internal constant FRAME = hex"001a6c65616e584d53533a6e31383a6833323a773476373254313437";

    /// @notice `Ver`: whether `signature` is a signature of `message` under `publicKey`. It
    ///         rejects unless the public key is 36 bytes, the message is 36 bytes, the signature
    ///         is 1894 bytes, the digest is a codeword and the path reaches the root of the key.
    function verify(bytes calldata publicKey, bytes calldata message, bytes calldata signature)
        internal
        pure
        returns (bool)
    {
        if (publicKey.length != KEY_LENGTH) return false;
        if (message.length != MESSAGE_LENGTH) return false;
        if (signature.length != SIGNATURE_LENGTH) return false;
        (bool codeword, bytes18 reached) = root(publicKey, message, signature);
        return codeword && reached == bytes18(publicKey[0:18]);
    }

    /// @notice `V_32 = Tree.fold(e, Ots.leaf(e, M, R, y), π)`: the root that `signature` reaches
    ///         from `message`, under `publicKey`, and whether its digest is a codeword.
    /// @dev The spec has no root for a digest that isn't a codeword. This one goes on with the
    ///      digits that the digest has, so a test can tell which of the two checks rejects a
    ///      signature. It reads the first 36 bytes of `publicKey`, the first 36 bytes of
    ///      `message` and the first 1894 bytes of `signature`, and reverts if any is shorter.
    function root(bytes calldata publicKey, bytes calldata message, bytes calldata signature)
        internal
        pure
        returns (bool codeword, bytes18 reached)
    {
        bytes18 pkRoot = bytes18(publicKey[0:18]);
        bytes18 parameter = bytes18(publicKey[18:36]);
        uint32 index = leafIndex(signature);
        bytes18 leaf;
        (codeword, leaf) = otsLeaf(
            parameter, pkRoot, index, message[0:36], bytes18(signature[4:22]), signature[22:1318]
        );
        reached = fold(parameter, index, leaf, signature[1318:1894]);
    }

    /// @notice `e`: the leaf index of a signature, which starts with `LE_32(e)`.
    function leafIndex(bytes calldata signature) internal pure returns (uint32) {
        return uint32(fromLe(signature[0:4]));
    }

    /// `Ots.leaf(e, M, R, y)`: the leaf of the one-time key `e` that the chain values `y` reach
    /// from the digest of `M` and `R`, and whether that digest is a codeword.
    function otsLeaf(
        bytes18 parameter,
        bytes18 pkRoot,
        uint32 e,
        bytes calldata message,
        bytes18 randomizer,
        bytes calldata values
    ) internal pure returns (bool codeword, bytes18 leaf) {
        uint256[CHAINS] memory x = digits(messageDigest(randomizer, parameter, pkRoot, e, message));

        // D is a codeword when its v digits sum to T.
        uint256 sum;
        for (uint256 i; i < CHAINS; i++) {
            sum += x[i];
        }
        codeword = sum == TARGET_SUM;

        // X_{0,e} = Th(A(0, 0, 1, e, 0, 0), C_{0,3} ‖ … ‖ C_{71,3}).
        leaf = th(parameter, adrs(ADRS_WOTS_PK, e, 0, 0), chainEnds(parameter, e, x, values));
    }

    /// `⌊Keccak(R ‖ P ‖ root ‖ M' ‖ BE_32(e))⌋_18`: the first 18 bytes of the digest of the
    /// framed message `M' = FRAME ‖ M` and the randomizer `R` for key `(root, P)` at leaf `e`.
    function messageDigest(
        bytes18 randomizer,
        bytes18 parameter,
        bytes18 pkRoot,
        uint32 e,
        bytes calldata message
    ) internal pure returns (bytes18) {
        return bytes18(
            keccak256(bytes.concat(randomizer, parameter, pkRoot, FRAME, message, bytes4(e)))
        );
    }

    /// The `v` digits of a digest, most significant first (FIPS 205 `base_2b`):
    /// `x_i = ⌊D_{⌊i/4⌋} / 2^{6 - 2 (i mod 4)}⌋ mod 4`.
    function digits(bytes18 digest) internal pure returns (uint256[CHAINS] memory x) {
        for (uint256 i; i < CHAINS; i++) {
            x[i] = (uint8(digest[i / 4]) >> (6 - 2 * (i % 4))) & 3;
        }
    }

    /// `C_{0,3} ‖ … ‖ C_{71,3}`: the ends of the chains of key `e`. `y_i` is the value of chain
    /// `i` at position `x_i`, and the walk goes from there to position 3.
    function chainEnds(bytes18 parameter, uint32 e, uint256[CHAINS] memory x, bytes calldata values)
        internal
        pure
        returns (bytes memory ends)
    {
        for (uint256 i; i < CHAINS; i++) {
            bytes18 value = bytes18(values[18 * i:18 * i + 18]);
            // C_{i,μ+1} = Th(A(0, 0, 0, e, i, μ), C_{i,μ}), for μ = x_i, …, 2.
            for (uint256 position = x[i]; position < 3; position++) {
                value = th(
                    parameter, adrs(ADRS_CHAIN, e, uint32(i), uint32(position)), bytes.concat(value)
                );
            }
            ends = bytes.concat(ends, value);
        }
    }

    /// `Tree.fold(e, X, π)`: the root that the leaf `X` of key `e` reaches with the path `π`,
    /// which has the sibling of each of its `h` levels.
    function fold(bytes18 parameter, uint32 e, bytes18 node, bytes calldata path)
        internal
        pure
        returns (bytes18)
    {
        for (uint256 level; level < HEIGHT; level++) {
            node = parent(parameter, e, level, node, bytes18(path[18 * level:18 * level + 18]));
        }
        return node;
    }

    /// `V_{λ+1} = Th(A(0, 0, 2, 0, λ + 1, ⌊e / 2^{λ+1}⌋), V_λ ‖ π_λ)`: the node above `V_λ`, the
    /// node at level `λ` of the path of key `e`, from its sibling `π_λ`. The two children are
    /// swapped when bit `λ` of `e` is one.
    function parent(bytes18 parameter, uint32 e, uint256 level, bytes18 node, bytes18 sibling)
        internal
        pure
        returns (bytes18)
    {
        bool swapped = ((e >> level) & 1) == 1;
        return th(
            parameter,
            adrs(ADRS_TREE, 0, uint32(level + 1), uint32(uint64(e) >> (level + 1))),
            swapped ? bytes.concat(sibling, node) : bytes.concat(node, sibling)
        );
    }

    /// `Th(A, x) = ⌊Keccak(P ‖ A ‖ x)⌋_18`: the first 18 bytes of the Keccak-256 of `P ‖ A ‖ x`.
    function th(bytes18 parameter, bytes22 a, bytes memory payload)
        internal
        pure
        returns (bytes18)
    {
        return bytes18(keccak256(bytes.concat(parameter, a, payload)));
    }

    /// `A(0, 0, t, e, w_2, w_3) = BE_8(0) ‖ BE_64(0) ‖ BE_8(t) ‖ BE_32(e) ‖ BE_32(w_2) ‖ BE_32(w_3)`:
    /// FIPS 205's 22-byte compressed address at layer 0 and tree 0.
    function adrs(uint8 typ, uint32 keypair, uint32 word2, uint32 word3)
        internal
        pure
        returns (bytes22)
    {
        return bytes22(
            bytes.concat(
                bytes1(0), bytes8(0), bytes1(typ), bytes4(keypair), bytes4(word2), bytes4(word3)
            )
        );
    }

    /// `LE⁻¹`: the integer that `encoded` is the little-endian encoding of.
    function fromLe(bytes memory encoded) private pure returns (uint256 z) {
        for (uint256 i; i < encoded.length; i++) {
            z += uint256(uint8(encoded[i])) << (8 * i);
        }
    }
}
