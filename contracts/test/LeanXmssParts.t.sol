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

    function isCodeword(bytes18 digest) internal view override returns (bool) {
        return parts.isCodeword(digest);
    }

    /// Checks the 32 nodes of the path of leaf `e` against the verifier with loops. `pathNode`
    /// gives the 40-byte prefix that the node at a level hashes (`first` ‖ `second` = `P ‖ A`),
    /// and whether the node below it is a right child. With two children after that prefix, on
    /// the sides that it says, the hash has to be the node that the verifier with loops computes
    /// from the same two.
    function checkPath(bytes18 parameter, uint32 e) internal view {
        bytes18 node = bytes18(keccak256(abi.encode(parameter, e, "node")));
        bytes18 sibling = bytes18(keccak256(abi.encode(parameter, e, "sibling")));
        for (uint256 level = 1; level <= 32; level++) {
            (bytes32 first, bytes8 second, bool right) =
                parts.pathNode(parameter, LeanXmssBuilder.indexOf(e), level);
            bytes memory children =
                right ? bytes.concat(sibling, node) : bytes.concat(node, sibling);
            bytes18 hashed = bytes18(keccak256(bytes.concat(first, second, children)));
            assertEq(
                hashed, loops.parent(parameter, e, level - 1, node, sibling), vm.toString(level)
            );
            (node, sibling) = (hashed, node);
        }
    }

    /// The nodes of the paths of leaves of several shapes, under four parameters: one bit set,
    /// one bit clear, runs of ones from each end, and the leaves at the ends.
    function test_PathNodesOfLeavesOfEveryShape() public view {
        bytes18[4] memory parameters = [
            bytes18(0),
            bytes18(type(uint144).max),
            bytes18(keccak256("a parameter")),
            bytes18(keccak256("another parameter"))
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

    function testFuzz_PathNodesOfAnyLeaf(bytes18 parameter, uint32 e) public view {
        checkPath(parameter, e);
    }

    /// A path has the levels 1 to 32, and `pathNode` reverts with no data at any other.
    function test_PathNodeRevertsAtAnotherLevel() public {
        vm.expectRevert(bytes(""));
        parts.pathNode(bytes18(0), bytes4(0), 0);
        vm.expectRevert(bytes(""));
        parts.pathNode(bytes18(0), bytes4(0), 33);
    }
}
