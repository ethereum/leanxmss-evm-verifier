// SPDX-License-Identifier: MIT
pragma solidity 0.8.38;

import {Vm} from "forge-std/Vm.sol";
import {LeanXmssVectors} from "./LeanXmssVectors.sol";

/// The cases that `vectors/` must have: leanVM's 12 and the ones of the nine suites of this
/// repository, each with its family, its name, the leaf that its signature carries and the checks
/// of a verification that it fails. `format.md`, next to the cases of a suite, says what each
/// family is for.
///
/// The generator in `xmss/` writes the cases and `cases.json`, the list of them. The tests take
/// what must exist from here and not from that list, which `VectorsTest` compares with this one.
/// So a generator that leaves a case out, or that writes a case at another leaf than its name
/// says, fails a test.
library LeanXmssSuites {
    // forge-lint: disable-next-line(screaming-snake-case-const)
    Vm private constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    /// The checks of a verification, as bits of `Case.fails`: the size of the three fields, that
    /// the digest is a codeword, and that the path reaches the root of the key.
    uint8 internal constant SIZE = 1;
    uint8 internal constant CODEWORD = 2;
    uint8 internal constant ROOT = 4;
    /// A change of what the digest hashes gives another digest, which is a codeword about once
    /// in 140,000, and other chain ends. So such a case fails both checks.
    uint8 internal constant BOTH = CODEWORD | ROOT;

    /// The three leaves that most families have a case at. Every node of the path is a left
    /// child at the first and a right child at the second, and the third has both in each byte
    /// of its index. It is the leaf of leanVM's test signature.
    uint32 internal constant FIRST = 0;
    uint32 internal constant LAST = 0xffffffff;
    uint32 internal constant MIXED = 0xa5c37e19;

    uint256 internal constant CASES = 755;
    /// How many of the cases verify.
    uint256 internal constant VALID = 233;

    struct Case {
        string suite;
        string family;
        /// The directory of the case.
        string name;
        /// The leaf index that the signature starts with. A signature of fewer than four bytes
        /// has none, and `noLeaf` says so.
        uint32 leaf;
        bool noLeaf;
        /// The checks that the case fails. A case that fails none verifies.
        uint8 fails;
    }

    /// The cases of a suite as they are added, the family that the next ones are of, and how
    /// many there are.
    struct List {
        Case[] cases;
        uint256 count;
        string suite;
        string family;
    }

    /// The path of a case, from `vectors/`. leanVM's cases are a directory deeper than ours.
    function path(Case memory c) internal pure returns (string memory) {
        if (LeanXmssVectors.eq(c.suite, "leanvm")) {
            return string.concat("leanvm/xmss/verify/", c.name);
        }
        return string.concat("verify/", c.suite, "/", c.name);
    }

    /// The output of a case: true when it fails no check, null when a field has the wrong
    /// length, and false otherwise. The spec checks the lengths first, so a case that fails the
    /// size fails nothing else.
    function output(Case memory c) internal pure returns (LeanXmssVectors.Output) {
        if (c.fails == 0) return LeanXmssVectors.Output.True;
        return c.fails == SIZE ? LeanXmssVectors.Output.Null : LeanXmssVectors.Output.False;
    }

    /// Every case, in the order of `cases.json`: suite by suite, and family by family.
    function all() internal pure returns (Case[] memory cases) {
        cases = new Case[](CASES);
        uint256 count;
        for (uint256 s; s < 10; s++) {
            Case[] memory part = suite(s);
            for (uint256 i; i < part.length; i++) {
                cases[count++] = part[i];
            }
        }
        require(count == CASES, "unexpected number of cases");
    }

    /// The cases of suite `s`, of the ten.
    function suite(uint256 s) internal pure returns (Case[] memory) {
        if (s == 0) return leanVm();
        if (s == 1) return valid();
        if (s == 2) return leafIndex();
        if (s == 3) return codeword();
        if (s == 4) return tampered();
        if (s == 5) return transplant();
        if (s == 6) return root();
        if (s == 7) return length();
        if (s == 8) return degenerate();
        if (s == 9) return fullKey();
        revert("no such suite");
    }

    // --- The suites ---------------------------------------------------------------------------

    /// leanVM's test signature, under a full key, and its 11 changes of it. The two `digit_sum`
    /// cases are signed for digests that aren't codewords, so they fail that check alone.
    function leanVm() internal pure returns (Case[] memory) {
        List memory list = start("leanvm");
        list.family = "valid";
        add(list, "verify_valid", MIXED, 0);
        list.family = "changed_byte";
        add(list, "verify_reject_leaf_index", MIXED ^ 1, BOTH);
        add(list, "verify_reject_randomizer", MIXED, BOTH);
        add(list, "verify_reject_first_chain_value", MIXED, ROOT);
        add(list, "verify_reject_last_chain_value", MIXED, ROOT);
        add(list, "verify_reject_first_path_node", MIXED, ROOT);
        add(list, "verify_reject_last_path_node", MIXED, ROOT);
        add(list, "verify_reject_root", MIXED, ROOT);
        add(list, "verify_reject_public_param", MIXED, BOTH);
        add(list, "verify_reject_message", MIXED, BOTH);
        list.family = "digit_sum";
        add(list, "verify_reject_digit_sum_132", MIXED, CODEWORD);
        add(list, "verify_reject_digit_sum_134", MIXED, CODEWORD);
        return done(list);
    }

    /// Signatures that verify. A leaf that two families have is a case of the first one, so the
    /// runs of ones start at two bits and stop at 30.
    function valid() internal pure returns (Case[] memory) {
        List memory list = start("valid");
        list.family = "bit";
        for (uint256 k; k < 32; k++) {
            add(list, numbered("bit_", k), uint32(1 << k), 0);
        }
        list.family = "all_but_bit";
        for (uint256 k; k < 32; k++) {
            add(list, numbered("all_but_bit_", k), ~uint32(1 << k), 0);
        }
        list.family = "low_ones";
        for (uint256 k = 2; k < 31; k++) {
            add(list, numbered("low_ones_", k), uint32((1 << k) - 1), 0);
        }
        list.family = "high_ones";
        for (uint256 k = 2; k < 31; k++) {
            add(list, numbered("high_ones_", k), ~uint32((1 << k) - 1), 0);
        }
        list.family = "named";
        uint32[16] memory named = namedLeaves();
        for (uint256 i; i < named.length; i++) {
            add(list, leafName(named[i]), named[i], 0);
        }
        list.family = "drawn";
        for (uint256 i; i < 32; i++) {
            add(list, numbered("drawn_", i), drawnLeaf(i), 0);
        }
        // Signatures at leaf 0 that take, together, each of the 64 chains at each digit.
        list.family = "arms_leaf0";
        for (uint256 i; i < 23; i++) {
            add(list, numbered("arms_leaf0_", i), FIRST, 0);
        }
        list.family = "range";
        uint32[16] memory range = rangeLeaves();
        for (uint256 i; i < range.length; i++) {
            add(list, numbered("range_", i), range[i], 0);
        }
        // The last leaf under the left child of the root and the first under the right one.
        list.family = "top_split";
        add(list, "top_split_0", 0x7fffffff, 0);
        add(list, "top_split_1", 0x80000000, 0);
        list.family = "unusual_bytes";
        add(list, "randomizer_zeros", FIRST, 0);
        add(list, "randomizer_ones", LAST, 0);
        add(list, "message_zeros", FIRST, 0);
        add(list, "message_ones", LAST, 0);
        add(list, "chain_values_zeros", FIRST, 0);
        add(list, "siblings_zeros", FIRST, 0);
        add(list, "last_sibling_zeros", FIRST, 0);
        add(list, "siblings_equal_to_nodes", MIXED, 0);
        add(list, "parameter_zeros", FIRST, 0);
        add(list, "parameter_ones", LAST, 0);
        add(list, "all_ones", LAST, 0);
        list.family = "zero_in_root";
        add(list, "root_first_byte_zero", FIRST, 0);
        add(list, "root_last_byte_zero", FIRST, 0);
        // A digest with a byte of `0x40`.
        list.family = "digest_byte";
        add(list, "digest_byte_40", FIRST, 0);
        list.family = "from_starts";
        atBases(list, "from_starts", 0);
        list.family = "refilled";
        atBases(list, "siblings_filled_again", 0);
        return done(list);
    }

    /// A valid signature with one bit of its index changed, and one with its index bytes in the
    /// other order.
    function leafIndex() internal pure returns (Case[] memory) {
        List memory list = start("leaf_index");
        uint32[3] memory base = bases();
        list.family = "changed_bit";
        for (uint256 b; b < base.length; b++) {
            for (uint256 k; k < 32; k++) {
                string memory name = string.concat(numbered("bit_", k), "_", leafName(base[b]));
                add(list, name, base[b] ^ uint32(1 << k), BOTH);
            }
        }
        list.family = "reversed_bytes";
        add(list, "reversed_leaf_01020304", 0x04030201, BOTH);
        return done(list);
    }

    /// Digests that aren't codewords, under the key with the root that the chains reach, so the
    /// codeword check alone rejects them. The sums 132 and 134 are at the three leaves, and the
    /// others at two of them, since some take millions of tries.
    function codeword() internal pure returns (Case[] memory) {
        List memory list = start("codeword");
        uint32[3] memory base = bases();
        list.family = "off_by_one";
        for (uint256 b; b < base.length; b++) {
            add(list, sumName(132, base[b]), base[b], CODEWORD);
        }
        for (uint256 b; b < base.length; b++) {
            add(list, sumName(134, base[b]), base[b], CODEWORD);
        }
        // 133 with one bit changed.
        list.family = "bit_of_sum";
        sums(list, 135);
        sums(list, 129);
        sums(list, 141);
        // 133 modulo 64, 32 and 16.
        list.family = "low_bits_of_sum";
        sums(list, 69);
        sums(list, 101);
        sums(list, 117);
        // The target of the two-layer scheme, and a digest that was a codeword in it.
        list.family = "old_target";
        sums(list, 106);
        add(list, "old_codeword_leaf_00000000", FIRST, CODEWORD);
        add(list, "old_codeword_leaf_a5c37e19", MIXED, CODEWORD);
        // The steps of the chains are 133.
        list.family = "steps";
        sums(list, 59);
        // 133 is `0x85`.
        list.family = "wrong_constant";
        sums(list, 85);
        return done(list);
    }

    /// A valid signature with one changed bit, another codeword, another key or another message.
    /// A changed bit is the low bit of the first byte of a part or the high bit of its last one.
    function tampered() internal pure returns (Case[] memory) {
        List memory list = start("tampered");
        uint32[3] memory base = bases();
        string[3] memory hashed = ["randomizer", "message", "parameter"];
        for (uint256 part; part < hashed.length; part++) {
            list.family = string.concat(hashed[part], "_bit");
            for (uint256 b; b < base.length; b++) {
                bothEnds(list, hashed[part], base[b], BOTH);
            }
        }
        // Another randomizer whose digest is a codeword too, so the root alone rejects.
        list.family = "other_codeword";
        atBases(list, "other_codeword", ROOT);
        // Chains 58 to 63 are the ones that the two-layer scheme didn't have.
        list.family = "chain_value_bit";
        uint8[11] memory chains = [0, 1, 31, 32, 57, 58, 59, 60, 61, 62, 63];
        for (uint256 b; b < base.length; b++) {
            for (uint256 i; i < chains.length; i++) {
                bothEnds(list, numbered("chain_", chains[i]), base[b], ROOT);
            }
        }
        list.family = "sibling_bit";
        uint8[7] memory levels = [1, 2, 15, 16, 17, 31, 32];
        for (uint256 b; b < base.length; b++) {
            for (uint256 i; i < levels.length; i++) {
                bothEnds(list, numbered("sibling_", levels[i]), base[b], ROOT);
            }
            add(list, string.concat("last_sibling_zeros_", leafName(base[b])), base[b], ROOT);
        }
        list.family = "other_key";
        for (uint256 b; b < base.length; b++) {
            add(list, string.concat("other_seed_", leafName(base[b])), base[b], BOTH);
            add(list, string.concat("other_range_", leafName(base[b])), base[b], BOTH);
        }
        list.family = "other_message";
        atBases(list, "other_message", BOTH);
        return done(list);
    }

    /// Parts of a valid signature moved: along a chain, between two places of the signature, and
    /// between two signatures of one key at leaves next to each other.
    function transplant() internal pure returns (Case[] memory) {
        List memory list = start("transplant");
        uint32[3] memory base = bases();
        list.family = "walked_chain";
        for (uint256 b; b < base.length; b++) {
            for (uint256 digit; digit < 3; digit++) {
                add(list, walked("next_step_digit_", digit, "", base[b]), base[b], ROOT);
            }
            for (uint256 digit; digit < 2; digit++) {
                add(list, walked("end_digit_", digit, "", base[b]), base[b], ROOT);
            }
        }
        // The value below the one of the signature, which only a signature built from chain
        // starts has.
        for (uint256 b; b < base.length; b++) {
            for (uint256 digit = 1; digit < 4; digit++) {
                string memory name = walked("step_before_digit_", digit, "_from_starts", base[b]);
                add(list, name, base[b], ROOT);
            }
        }
        list.family = "swapped_chain_values";
        for (uint256 b; b < base.length; b++) {
            add(list, string.concat("chains_00_01_", leafName(base[b])), base[b], ROOT);
            add(list, string.concat("chains_00_63_", leafName(base[b])), base[b], ROOT);
            add(list, string.concat("chains_31_32_", leafName(base[b])), base[b], ROOT);
        }
        list.family = "swapped_siblings";
        for (uint256 b; b < base.length; b++) {
            add(list, string.concat("siblings_01_02_", leafName(base[b])), base[b], ROOT);
            add(list, string.concat("siblings_16_17_", leafName(base[b])), base[b], ROOT);
            add(list, string.concat("siblings_31_32_", leafName(base[b])), base[b], ROOT);
        }
        // The first two leaves of the key of `range`, which share a parent, and the two of
        // `top_split`, whose paths have no sibling in common.
        list.family = "two_signatures";
        twoSignatures(list, "range_01", 1, "range_00", 0);
        twoSignatures(list, "range_00", 0, "range_01", 1);
        twoSignatures(list, "top_split_1", 0x80000000, "top_split_0", 0x7fffffff);
        twoSignatures(list, "top_split_0", 0x7fffffff, "top_split_1", 0x80000000);
        return done(list);
    }

    /// A valid signature under a key with another root, and what stops early under a root of
    /// zeros. Most families are at leaf 0, since the comparison of the root doesn't depend on
    /// the leaf. The two about the path are also at `0x00000100`, whose high half is zero.
    function root() internal pure returns (Case[] memory) {
        List memory list = start("root");
        uint32[3] memory base = bases();
        list.family = "zero_root_early_exit";
        add(list, "not_codeword", FIRST, BOTH);
        add(list, Case("", "", "signature_0000_bytes", 0, true, SIZE));
        add(list, "signature_1555_bytes", FIRST, SIZE);
        add(list, "signature_1557_bytes", FIRST, SIZE);
        add(list, "signature_2404_bytes", FIRST, SIZE);
        list.family = "zero_root";
        atBases(list, "zero_root", ROOT);
        list.family = "zero_key";
        add(list, "zero_key", FIRST, ROOT);
        // One bit in each byte of the root at leaf 0, and the bits and the bytes at its two ends
        // at the other leaves.
        list.family = "changed_bit";
        for (uint256 i; i < 16; i++) {
            add(list, string.concat(numbered("root_byte_", i), "_leaf_00000000"), FIRST, ROOT);
        }
        for (uint256 b; b < base.length; b++) {
            add(list, string.concat("root_first_bit_", leafName(base[b])), base[b], ROOT);
            add(list, string.concat("root_last_bit_", leafName(base[b])), base[b], ROOT);
        }
        for (uint256 b = 1; b < base.length; b++) {
            add(list, string.concat("root_byte_00_", leafName(base[b])), base[b], ROOT);
            add(list, string.concat("root_byte_15_", leafName(base[b])), base[b], ROOT);
        }
        // The same change in each part of the root, which a comparison that folds the parts
        // together accepts.
        list.family = "folded_halves";
        add(list, "same_bit_in_both_halves_leaf_00000000", FIRST, ROOT);
        add(list, "same_bytes_in_both_halves_leaf_00000000", FIRST, ROOT);
        add(list, "same_bit_in_four_quarters_leaf_00000000", FIRST, ROOT);
        add(list, "same_bytes_in_four_quarters_leaf_00000000", FIRST, ROOT);
        add(list, "same_bit_in_every_byte_leaf_00000000", FIRST, ROOT);

        string[3] memory paths = ["leaf_00000000", "bit_08", "leaf_a5c37e19"];
        uint32[3] memory leaves = [FIRST, 0x00000100, MIXED];
        // The root that comes out when the two children of one level are swapped.
        list.family = "swapped_children";
        uint8[4] memory levels = [1, 16, 17, 32];
        for (uint256 p; p < paths.length; p++) {
            for (uint256 i; i < levels.length; i++) {
                string memory name = numbered("swapped_children_", levels[i]);
                add(list, string.concat(name, "_", paths[p]), leaves[p], ROOT);
            }
        }
        // A key whose root is a value that the path has before its root.
        list.family = "value_on_the_way";
        for (uint256 p; p < paths.length; p++) {
            add(list, string.concat("leaf_hash_", paths[p]), leaves[p], ROOT);
            for (uint256 level = 1; level < 32; level++) {
                add(list, string.concat(numbered("node_", level), "_", paths[p]), leaves[p], ROOT);
            }
            add(list, string.concat("last_sibling_", paths[p]), leaves[p], ROOT);
        }
        // The parameter is then another one, so the digest is too.
        list.family = "swapped_halves_of_key";
        atBases(list, "swapped_halves", BOTH);
        list.family = "refilled";
        atBases(list, "under_old_root_siblings_filled_again", ROOT);
        return done(list);
    }

    /// A field of another size. Every case is at leaf 0 but the one with no signature.
    function length() internal pure returns (Case[] memory) {
        List memory list = start("length");
        list.family = "shorter";
        add(list, "without_last_byte", FIRST, SIZE);
        add(list, "without_last_sibling", FIRST, SIZE);
        list.family = "longer";
        // 256 more bytes keep the low byte of the size, and 848 more give the size of a two-layer
        // signature.
        uint16[6] memory more = [uint16(1), 16, 32, 256, 848, 1556];
        for (uint256 i; i < more.length; i++) {
            string memory name = string.concat("more_", padded(more[i], 4));
            add(list, string.concat(name, "_zeros"), FIRST, SIZE);
            add(list, string.concat(name, "_ones"), FIRST, SIZE);
        }
        add(list, "signature_twice", FIRST, SIZE);
        // The two-layer signature, which verified, and its first 1556 bytes, which are the right
        // size.
        list.family = "old_size";
        add(list, "two_layer", FIRST, SIZE);
        add(list, "two_layer_first_1556", FIRST, BOTH);
        list.family = "key_or_message";
        add(list, "key_31_bytes", FIRST, SIZE);
        add(list, "key_33_bytes", FIRST, SIZE);
        add(list, "message_31_bytes", FIRST, SIZE);
        add(list, "message_33_bytes", FIRST, SIZE);
        add(list, Case("", "", "empty_signature", 0, true, SIZE));
        return done(list);
    }

    /// The three fields at zeros, and at `0xff`.
    function degenerate() internal pure returns (Case[] memory) {
        List memory list = start("degenerate");
        list.family = "same_byte";
        add(list, "zeros", FIRST, BOTH);
        add(list, "ones", LAST, BOTH);
        return done(list);
    }

    /// The signature at the leaf before leanVM's test signature, under the same full key, and
    /// the parts that the two exchange.
    function fullKey() internal pure returns (Case[] memory) {
        List memory list = start("full_key");
        list.family = "next_leaf";
        add(list, "leaf_a5c37e18", MIXED ^ 1, 0);
        list.family = "two_signatures";
        twoSignatures(list, "leaf_a5c37e18", MIXED ^ 1, "verify_valid", MIXED);
        twoSignatures(list, "verify_valid", MIXED, "leaf_a5c37e18", MIXED ^ 1);
        return done(list);
    }

    // --- The leaves ---------------------------------------------------------------------------

    function bases() internal pure returns (uint32[3] memory) {
        return [FIRST, LAST, MIXED];
    }

    /// The leaves of the `named` family: the three of `bases`, patterns of bits across the four
    /// bytes of the index, two bits on each side of a byte, and the first and the last bit.
    function namedLeaves() internal pure returns (uint32[16] memory) {
        return [
            FIRST,
            LAST,
            MIXED,
            0x55555555,
            0xaaaaaaaa,
            0x5a5a5a5a,
            0xa5a5a5a5,
            0x00ff00ff,
            0xff00ff00,
            0x01020304,
            0x12345678,
            0xdeadbeef,
            0x00000180,
            0x00018000,
            0x01800000,
            0x80000001
        ];
    }

    /// Leaf `i` of the `drawn` family: the first four bytes of the hash of a label, as the
    /// generator draws it. It takes the next attempt for a leaf that another case has, which
    /// none of these needed.
    function drawnLeaf(uint256 i) internal pure returns (uint32) {
        return drawn(string.concat("valid drawn leaf ", vm.toString(i), " attempt 0"));
    }

    /// The leaves of the `range` family, which one key over the first 2^16 leaves signs: the
    /// first two, the last, and 13 drawn ones, in order.
    function rangeLeaves() internal pure returns (uint32[16] memory leaves) {
        leaves[0] = 0;
        leaves[1] = 1;
        leaves[2] = 0xffff;
        uint256 count = 3;
        for (uint256 attempt; count < leaves.length; attempt++) {
            uint32 leaf =
                drawn(string.concat("valid range leaf attempt ", vm.toString(attempt))) & 0xffff;
            // Each leaf goes before the ones above it, unless the list has it.
            uint256 place;
            while (place < count && leaves[place] < leaf) place++;
            if (place < count && leaves[place] == leaf) continue;
            for (uint256 i = count; i > place; i--) {
                leaves[i] = leaves[i - 1];
            }
            leaves[place] = leaf;
            count++;
        }
    }

    /// The first four bytes of the hash of a label of the generator, as a little-endian number.
    function drawn(string memory label) private pure returns (uint32 leaf) {
        bytes32 hash = keccak256(bytes(string.concat("leanxmss-evm-verifier ", label)));
        for (uint256 i; i < 4; i++) {
            leaf |= uint32(uint8(hash[i])) << uint32(8 * i);
        }
    }

    // --- The names ----------------------------------------------------------------------------

    /// `leaf_<8 hex digits>`.
    function leafName(uint32 leaf) internal pure returns (string memory) {
        bytes memory digits = "0123456789abcdef";
        bytes memory name = "leaf_00000000";
        for (uint256 i; i < 8; i++) {
            name[12 - i] = digits[(leaf >> (4 * i)) & 0xf];
        }
        return string(name);
    }

    /// A number in decimal, with zeros before it up to `width` digits.
    function padded(uint256 number, uint256 width) internal pure returns (string memory text) {
        text = vm.toString(number);
        while (bytes(text).length < width) text = string.concat("0", text);
    }

    /// A prefix and a number of two digits.
    function numbered(string memory prefix, uint256 number) internal pure returns (string memory) {
        return string.concat(prefix, padded(number, 2));
    }

    function sumName(uint256 sum, uint32 leaf) private pure returns (string memory) {
        return string.concat("sum_", padded(sum, 3), "_", leafName(leaf));
    }

    function walked(string memory prefix, uint256 digit, string memory suffix, uint32 leaf)
        private
        pure
        returns (string memory)
    {
        return string.concat(prefix, vm.toString(digit), suffix, "_", leafName(leaf));
    }

    // --- The lists ----------------------------------------------------------------------------

    function start(string memory name) private pure returns (List memory list) {
        list.cases = new Case[](256);
        list.suite = name;
    }

    function add(List memory list, string memory name, uint32 leaf, uint8 fails) private pure {
        add(list, Case("", "", name, leaf, false, fails));
    }

    function add(List memory list, Case memory c) private pure {
        c.suite = list.suite;
        c.family = list.family;
        list.cases[list.count++] = c;
    }

    function done(List memory list) private pure returns (Case[] memory cases) {
        cases = list.cases;
        uint256 count = list.count;
        assembly ("memory-safe") {
            mstore(cases, count)
        }
    }

    /// A case at each of the three leaves of `bases`, named `<prefix>_leaf_<leaf>`.
    function atBases(List memory list, string memory prefix, uint8 fails) private pure {
        uint32[3] memory base = bases();
        for (uint256 b; b < base.length; b++) {
            add(list, string.concat(prefix, "_", leafName(base[b])), base[b], fails);
        }
    }

    /// The low bit of the first byte of a part changed, and the high bit of its last byte.
    function bothEnds(List memory list, string memory part, uint32 leaf, uint8 fails) private pure {
        add(list, string.concat(part, "_first_byte_", leafName(leaf)), leaf, fails);
        add(list, string.concat(part, "_last_byte_", leafName(leaf)), leaf, fails);
    }

    /// A digest with that sum at the first leaf and at the mixed one.
    function sums(List memory list, uint256 sum) private pure {
        add(list, sumName(sum, FIRST), FIRST, CODEWORD);
        add(list, sumName(sum, MIXED), MIXED, CODEWORD);
    }

    /// The signature `into` with a part of `from`, another signature of the same key: its path,
    /// its chain values, its randomizer or its index. The first two keep the digest. With the
    /// index of the other one, the case is at the other leaf.
    function twoSignatures(
        List memory list,
        string memory from,
        uint32 fromLeaf,
        string memory into,
        uint32 intoLeaf
    ) private pure {
        string memory rest = string.concat("_of_", from, "_in_", into);
        add(list, string.concat("path", rest), intoLeaf, ROOT);
        add(list, string.concat("chain_values", rest), intoLeaf, ROOT);
        add(list, string.concat("randomizer", rest), intoLeaf, BOTH);
        add(list, string.concat("index", rest), fromLeaf, BOTH);
    }
}
