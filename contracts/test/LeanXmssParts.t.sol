// SPDX-License-Identifier: MIT
pragma solidity 0.8.38;

import {CodewordCheckConformance} from "./CodewordCheckConformance.sol";
import {LeanXmssBuilder} from "./helpers/LeanXmssBuilder.sol";
import {LeanXmssParts} from "./helpers/LeanXmssParts.sol";

/// The two parts of the unrolled verifier that have no hash in them, which
/// `scripts/generate-verifier.py` also writes alone in `LeanXmssParts`: the codeword check, and
/// the address of a node of the path.
contract LeanXmssPartsTest is CodewordCheckConformance {
    LeanXmssParts internal parts;

    function setUp() public override {
        super.setUp();
        parts = new LeanXmssParts();
    }

    function isCodeword(bytes16 digest) internal view override returns (bool) {
        return parts.isCodeword(digest);
    }

    /// Checks the 32 nodes of the path of leaf `e` against the verifier with loops. `pathNode`
    /// gives the first word that the node at a level hashes, `P ‖ A`, and whether the node below
    /// it is a right child. With two children after that word, on the sides that it says, the
    /// hash has to be the node that the verifier with loops computes from the same two.
    function checkPath(bytes16 parameter, uint32 e) internal view {
        bytes16 node = bytes16(keccak256(abi.encode(parameter, e, "node")));
        bytes16 sibling = bytes16(keccak256(abi.encode(parameter, e, "sibling")));
        for (uint256 level = 1; level <= 32; level++) {
            (bytes32 first, bool right) =
                parts.pathNode(parameter, LeanXmssBuilder.indexOf(e), level);
            bytes memory children =
                right ? bytes.concat(sibling, node) : bytes.concat(node, sibling);
            bytes16 hashed = bytes16(keccak256(bytes.concat(first, children)));
            assertEq(
                hashed, loops.parent(parameter, e, level - 1, node, sibling), vm.toString(level)
            );
            (node, sibling) = (hashed, node);
        }
    }

    /// The nodes of the paths of leaves of several shapes, under four parameters: one bit set,
    /// one bit clear, runs of ones from each end, and the leaves at the ends. The bits of the
    /// index of a node come from up to two bytes of the leaf index, with a shift and a mask for
    /// each, and they share a word with the parameter.
    function test_PathNodesOfLeavesOfEveryShape() public view {
        bytes16[4] memory parameters = [
            bytes16(0),
            bytes16(type(uint128).max),
            bytes16(keccak256("a parameter")),
            bytes16(keccak256("another parameter"))
        ];
        for (uint256 p; p < parameters.length; p++) {
            checkPath(parameters[p], 0);
            checkPath(parameters[p], type(uint32).max);
            for (uint256 k; k < 32; k++) {
                checkPath(parameters[p], uint32(1 << k));
                checkPath(parameters[p], ~uint32(1 << k));
                checkPath(parameters[p], uint32((1 << k) - 1));
                checkPath(parameters[p], ~uint32((1 << k) - 1));
            }
        }
    }

    function testFuzz_PathNodesOfAnyLeaf(bytes16 parameter, uint32 e) public view {
        checkPath(parameter, e);
    }

    /// A path has the levels 1 to 32, and `pathNode` reverts with no data at any other.
    function test_PathNodeRevertsAtAnotherLevel() public {
        vm.expectRevert(bytes(""));
        parts.pathNode(bytes16(0), bytes4(0), 0);
        vm.expectRevert(bytes(""));
        parts.pathNode(bytes16(0), bytes4(0), 33);
    }
}
