// SPDX-License-Identifier: MIT
pragma solidity 0.8.38;

import {Test} from "forge-std/Test.sol";
import {Vm} from "forge-std/Vm.sol";
import {LeanXmssBuilder} from "./helpers/LeanXmssBuilder.sol";
import {LeanXmssReferenceHarness} from "./helpers/LeanXmssHarnesses.sol";
import {LeanXmssSuites} from "./helpers/LeanXmssSuites.sol";
import {LeanXmssVectors} from "./helpers/LeanXmssVectors.sol";

/// The vectors are the ones that `LeanXmssSuites` names: `cases.json` lists those cases and no
/// other, and the directories of `vectors/` are those cases and no other. The tests of the
/// verifiers, in `VerifierConformance`, then run on what `LeanXmssSuites` names.
contract VectorsTest is Test {
    /// `cases.json` has the cases of `LeanXmssSuites`, in its order, each with its suite, its
    /// family, its leaf, its output and the checks that it fails. The generator writes the list
    /// from what its own verification finds for each case, so the two are written apart.
    function test_CasesJsonListsTheCasesOfTheSuites() public view {
        string memory list = vm.readFile(LeanXmssVectors.CASES);
        string[] memory paths = strings(list, ".cases[*].path");
        string[] memory suites = strings(list, ".cases[*].suite");
        string[] memory families = strings(list, ".cases[*].family");
        uint256[] memory leaves = abi.decode(vm.parseJson(list, ".cases[*].leaf"), (uint256[]));
        string[][] memory fails = abi.decode(vm.parseJson(list, ".cases[*].fails"), (string[][]));
        // A value of null reads as zero in a list of every case, so a leaf of null would pass for
        // leaf 0, and an output of null for false. These lists have the cases that have a leaf,
        // and the ones with each of the two other outputs.
        string[] memory withLeaf = strings(list, ".cases[?(@.leaf >= 0)].path");
        string[] memory accepted = strings(list, ".cases[?(@.output == true)].path");
        string[] memory rejected = strings(list, ".cases[?(@.output == false)].path");

        LeanXmssSuites.Case[] memory cases = LeanXmssSuites.all();
        assertEq(paths.length, cases.length);
        uint256[3] memory seen;
        for (uint256 i; i < cases.length; i++) {
            LeanXmssSuites.Case memory c = cases[i];
            string memory path = LeanXmssSuites.path(c);
            assertEq(paths[i], path);
            assertEq(suites[i], c.suite, path);
            assertEq(families[i], c.family, path);
            assertEq(leaves[i], c.leaf, path);
            assertEq(failsOf(fails[i]), c.fails, path);
            if (!c.noLeaf) assertEq(withLeaf[seen[0]++], path);
            LeanXmssVectors.Output output = LeanXmssSuites.output(c);
            if (output == LeanXmssVectors.Output.True) assertEq(accepted[seen[1]++], path);
            if (output == LeanXmssVectors.Output.False) assertEq(rejected[seen[2]++], path);
        }
        // The cases in none of the two lists have an output of null, and they are 25.
        assertEq(withLeaf.length, seen[0]);
        assertEq(accepted.length, seen[1]);
        assertEq(rejected.length, seen[2]);
        assertEq(cases.length - seen[1] - seen[2], 25);
    }

    /// The strings that a path with several matches gives in a JSON document.
    function strings(string memory json, string memory key)
        internal
        pure
        returns (string[] memory)
    {
        return abi.decode(vm.parseJson(json, key), (string[]));
    }

    /// The checks that an entry of `cases.json` fails, as the bits of `LeanXmssSuites`. The list
    /// has them in the order of a verification.
    function failsOf(string[] memory names) internal pure returns (uint8 fails) {
        string[3] memory checks = ["size", "codeword", "root"];
        uint256 next;
        for (uint256 check; check < checks.length; check++) {
            if (next < names.length && LeanXmssVectors.eq(names[next], checks[check])) {
                fails |= uint8(1 << check);
                next++;
            }
        }
        assertEq(next, names.length, "unexpected check");
    }

    /// `vectors/` has a directory for each case and no other one: leanVM's are the directories
    /// of `leanvm/xmss/verify`, and ours the ones of each directory of `verify`. The cases of
    /// `LeanXmssSuites` are as many, their paths differ and each one has its file, which the
    /// tests of the verifiers read.
    function test_TheDirectoriesAreTheCasesOfTheSuites() public view {
        LeanXmssSuites.Case[] memory cases = LeanXmssSuites.all();
        bytes32[] memory hashes = new bytes32[](cases.length);
        for (uint256 i; i < cases.length; i++) {
            string memory path = LeanXmssSuites.path(cases[i]);
            assertTrue(vm.isFile(string.concat(LeanXmssVectors.VECTORS, path, "/data.yaml")), path);
            hashes[i] = keccak256(bytes(path));
            for (uint256 j; j < i; j++) {
                assertTrue(hashes[i] != hashes[j], path);
            }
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
    function test_OnlyTheValidCasesVerify() public pure {
        LeanXmssSuites.Case[] memory cases = LeanXmssSuites.all();
        uint256 verified;
        for (uint256 i; i < cases.length; i++) {
            LeanXmssSuites.Case memory c = cases[i];
            if (c.fails == 0) verified++;
            bool expected = LeanXmssVectors.eq(c.suite, "valid")
                || LeanXmssVectors.eq(c.name, "verify_valid")
                || LeanXmssVectors.eq(c.name, "leaf_a5c37e18");
            assertEq(c.fails == 0, expected, c.name);
        }
        assertEq(verified, LeanXmssSuites.VALID);
    }

    /// The cases that verify take each of the 64 chains at each of its four digits, twice: over
    /// the cases at leaf 0, where a proof of possession is, and over the cases at the other
    /// leaves. A chain is walked from its digit, and the unrolled verifier has code of its own
    /// for each chain, which branches on the digit. Its path has other code at leaf 0 too. Each
    /// verifier accepts these cases in the replay of the suites, so every branch of a verifier
    /// runs on a signature that it accepts.
    function test_ValidCasesTakeEveryArm() public {
        LeanXmssReferenceHarness loops = new LeanXmssReferenceHarness();
        LeanXmssSuites.Case[] memory all = LeanXmssSuites.all();
        bool[4][64][2] memory taken;
        uint256[2] memory cases;
        for (uint256 i; i < all.length; i++) {
            if (all[i].fails != 0) continue;
            (uint256 place, uint256[64] memory digits) =
                this.digitsOfCase(loops, LeanXmssSuites.path(all[i]));
            cases[place]++;
            for (uint256 chain; chain < 64; chain++) {
                taken[place][chain][digits[chain]] = true;
            }
        }
        for (uint256 place; place < 2; place++) {
            for (uint256 arm; arm < 256; arm++) {
                assertTrue(taken[place][arm / 4][arm % 4], vm.toString(256 * place + arm));
            }
        }
        assertEq(cases[0] + cases[1], LeanXmssSuites.VALID);
        assertGt(cases[0], 0);
    }

    /// The digits of the digest of a case, as the verifier with loops reads them. Returns 0
    /// with them for a case at leaf 0, and 1 for one at another leaf.
    function digitsOfCase(LeanXmssReferenceHarness loops, string calldata path)
        external
        view
        returns (uint256 place, uint256[64] memory digits)
    {
        LeanXmssVectors.VerifyCase memory c = LeanXmssVectors.load(path);
        uint32 leaf = LeanXmssBuilder.leafOf(c.signature);
        bytes16 digest = loops.messageDigest(
            LeanXmssBuilder.parameterOf(bytes32(c.publicKey)),
            leaf,
            bytes32(c.message),
            LeanXmssBuilder.randomizerOf(c.signature)
        );
        return (leaf == 0 ? 0 : 1, loops.digits(digest));
    }

    /// The families of `valid` with a key per case have no leaf twice: the single bits, the runs
    /// of ones, the named leaves and the drawn ones.
    function test_TheLeavesOfTheValidFamiliesDiffer() public pure {
        LeanXmssSuites.Case[] memory cases = LeanXmssSuites.valid();
        uint256 count;
        for (; !LeanXmssVectors.eq(cases[count].family, "arms_leaf0"); count++) {
            for (uint256 j; j < count; j++) {
                assertTrue(cases[count].leaf != cases[j].leaf, cases[count].name);
            }
        }
        assertEq(count, 170);
    }
}
