// SPDX-License-Identifier: MIT
pragma solidity 0.8.38;

import {Test} from "forge-std/Test.sol";
import {Vm} from "forge-std/Vm.sol";
import {LeanXmssBuilder} from "./helpers/LeanXmssBuilder.sol";
import {LeanXmssReferenceHarness} from "./helpers/LeanXmssHarnesses.sol";
import {LeanXmssVectors} from "./helpers/LeanXmssVectors.sol";

/// What `forge test` can say alone about `cases.json`, the list of the cases that the tests of
/// the verifiers run on: it has the number of cases of each suite, and the directories of
/// `vectors/` are those cases and no other. So a list that was cut short fails here.
///
/// Which cases a suite has to have, by name, is in the tests of the generator,
/// `xmss/src/suites/tests.rs`, and CI fails unless the committed list is the one that the
/// generator writes.
contract VectorsTest is Test {
    /// The list has the ten suites in order, each with its number of cases: 756 together.
    function test_TheSuitesHaveTheirNumbersOfCases() public view {
        string[10] memory suites = [
            "leanvm",
            "valid",
            "leaf_index",
            "codeword",
            "tampered",
            "transplant",
            "root",
            "length",
            "degenerate",
            "full_key"
        ];
        uint8[10] memory counts = [12, 231, 97, 22, 147, 58, 158, 20, 2, 9];
        LeanXmssVectors.Case[] memory cases = LeanXmssVectors.cases();
        uint256 next;
        for (uint256 s; s < suites.length; s++) {
            for (uint256 i; i < counts[s]; i++) {
                assertLt(next, cases.length, suites[s]);
                assertEq(cases[next].suite, suites[s], cases[next].path);
                next++;
            }
        }
        assertEq(next, cases.length);
        assertEq(next, 756);
    }

    /// The output that the list has for a case is the one that follows from the checks that it
    /// says the case fails, which is what the tests of the verifiers read. And the list has a
    /// leaf for every case but the ones whose signature has fewer than four bytes. A value of
    /// null reads as zero in a list of every case, so a leaf of null would pass for leaf 0 and
    /// an output of null for false. So the cases with each of the two other outputs, and the
    /// ones with a leaf, are read apart.
    function test_TheOutputsAndTheLeavesOfTheList() public view {
        LeanXmssVectors.Case[] memory cases = LeanXmssVectors.cases();
        string[] memory accepted = LeanXmssVectors.withOutput("true");
        string[] memory rejected = LeanXmssVectors.withOutput("false");
        string[] memory withLeaf = LeanXmssVectors.withLeaf();
        uint256[3] memory seen;
        uint256 noLeaf;
        for (uint256 i; i < cases.length; i++) {
            LeanXmssVectors.Case memory c = cases[i];
            LeanXmssVectors.Output output = LeanXmssVectors.outputOf(c.fails);
            if (output == LeanXmssVectors.Output.True) assertEq(accepted[seen[0]++], c.path);
            if (output == LeanXmssVectors.Output.False) assertEq(rejected[seen[1]++], c.path);
            if (seen[2] < withLeaf.length && LeanXmssVectors.eq(withLeaf[seen[2]], c.path)) {
                seen[2]++;
            } else {
                assertEq(c.leaf, 0, c.path);
                assertLt(LeanXmssVectors.load(c.path).signature.length, 4, c.path);
                noLeaf++;
            }
        }
        assertEq(seen[0], accepted.length);
        assertEq(seen[0], LeanXmssVectors.VALID);
        assertEq(seen[1], rejected.length);
        assertEq(seen[1], 500);
        // The cases in none of the two lists have an output of null.
        assertEq(cases.length - seen[0] - seen[1], 23);
        assertEq(seen[2], withLeaf.length);
        assertEq(noLeaf, 2);
    }

    /// `vectors/` has a directory for each case and no other one: leanVM's are the directories
    /// of `leanvm/xmss/verify`, and ours the ones of each directory of `verify`. The cases of
    /// the list are as many, their paths differ and each one has its file, which the tests of
    /// the verifiers read.
    function test_TheDirectoriesAreTheCasesOfTheList() public view {
        LeanXmssVectors.Case[] memory cases = LeanXmssVectors.cases();
        bytes32[] memory hashes = new bytes32[](cases.length);
        for (uint256 i; i < cases.length; i++) {
            string memory path = cases[i].path;
            assertTrue(vm.isFile(string.concat(LeanXmssVectors.VECTORS, path, "/data.yaml")), path);
            hashes[i] = keccak256(bytes(path));
            for (uint256 j; j < i; j++) {
                assertTrue(hashes[i] != hashes[j], path);
            }
            // A case is in the directory of its suite.
            string memory dir = LeanXmssVectors.eq(cases[i].suite, "leanvm")
                ? "leanvm/xmss/verify/"
                : string.concat("verify/", cases[i].suite, "/");
            assertEq(path, string.concat(dir, LeanXmssVectors.nameOf(cases[i])));
        }
        uint256 found = directories(string.concat(LeanXmssVectors.VECTORS, "leanvm/xmss/verify"));
        Vm.DirEntry[] memory suites = vm.readDir(string.concat(LeanXmssVectors.VECTORS, "verify"));
        assertEq(suites.length, 9);
        for (uint256 i; i < suites.length; i++) {
            assertTrue(suites[i].isDir, suites[i].path);
            found += directories(suites[i].path);
        }
        assertEq(found, cases.length);
    }

    /// How many directories `dir` has. Every other entry of it has to be its `format.md`.
    function directories(string memory dir) internal view returns (uint256 count) {
        Vm.DirEntry[] memory entries = vm.readDir(dir);
        uint256 files;
        for (uint256 i; i < entries.length; i++) {
            if (entries[i].isDir) count++;
            else files++;
        }
        assertEq(files, 1, dir);
        assertTrue(vm.isFile(string.concat(dir, "/format.md")), dir);
    }

    /// 233 cases verify. The cases of our suites other than `valid` are rejected, but for the
    /// one signature of `full_key`, and so are leanVM's other than its test signature.
    function test_OnlyTheValidCasesVerify() public view {
        LeanXmssVectors.Case[] memory cases = LeanXmssVectors.cases();
        uint256 verified;
        for (uint256 i; i < cases.length; i++) {
            LeanXmssVectors.Case memory c = cases[i];
            if (c.fails == 0) verified++;
            bool expected = LeanXmssVectors.eq(c.suite, "valid")
                || LeanXmssVectors.eq(c.path, "leanvm/xmss/verify/verify_valid")
                || LeanXmssVectors.eq(c.path, "verify/full_key/leaf_a5c37e18");
            assertEq(c.fails == 0, expected, c.path);
        }
        assertEq(verified, LeanXmssVectors.VALID);
    }

    /// The cases that verify take each of the 72 chains at each of its four digits, twice: over
    /// the cases at leaf 0, where a proof of possession is, and over the cases at the other
    /// leaves. A chain is walked from its digit, and the unrolled verifier has code of its own
    /// for each chain, which branches on the digit. Its path has other code at leaf 0 too. Each
    /// verifier accepts these cases in the replay of the suites, so every branch of a verifier
    /// runs on a signature that it accepts.
    function test_ValidCasesTakeEveryArm() public {
        LeanXmssReferenceHarness loops = new LeanXmssReferenceHarness();
        LeanXmssVectors.Case[] memory all = LeanXmssVectors.cases();
        bool[4][72][2] memory taken;
        uint256[2] memory cases;
        for (uint256 i; i < all.length; i++) {
            if (all[i].fails != 0) continue;
            (uint256 place, uint256[72] memory digits) = this.digitsOfCase(loops, all[i].path);
            cases[place]++;
            for (uint256 chain; chain < 72; chain++) {
                taken[place][chain][digits[chain]] = true;
            }
        }
        for (uint256 place; place < 2; place++) {
            for (uint256 arm; arm < 288; arm++) {
                assertTrue(taken[place][arm / 4][arm % 4], vm.toString(288 * place + arm));
            }
        }
        assertEq(cases[0] + cases[1], LeanXmssVectors.VALID);
        assertGt(cases[0], 0);
    }

    /// The digits of the digest of a case, as the verifier with loops reads them. Returns 0
    /// with them for a case at leaf 0, and 1 for one at another leaf.
    function digitsOfCase(LeanXmssReferenceHarness loops, string calldata path)
        external
        view
        returns (uint256 place, uint256[72] memory digits)
    {
        LeanXmssVectors.VerifyCase memory c = LeanXmssVectors.load(path);
        uint32 leaf = LeanXmssBuilder.leafOf(c.signature);
        bytes18 digest = loops.messageDigest(
            LeanXmssBuilder.randomizerOf(c.signature),
            LeanXmssBuilder.parameterOf(c.publicKey),
            LeanXmssBuilder.rootOf(c.publicKey),
            leaf,
            c.message
        );
        return (leaf == 0 ? 0 : 1, loops.digits(digest));
    }

    /// The families of `valid` with a key per case have no leaf twice: the single bits, the runs
    /// of ones, the named leaves and the drawn ones.
    function test_TheLeavesOfTheValidFamiliesDiffer() public view {
        LeanXmssVectors.Case[] memory cases = LeanXmssVectors.casesOf("valid");
        uint256 count;
        for (; !LeanXmssVectors.eq(cases[count].family, "arms_leaf0"); count++) {
            for (uint256 j; j < count; j++) {
                assertTrue(cases[count].leaf != cases[j].leaf, cases[count].path);
            }
        }
        assertEq(count, 170);
    }
}
