# Integer bounds and upper witnesses for square packings in a disk

[Statements](Challenge.lean) · [Proof](Solution.lean) · [Scope and provenance](formalization.yaml) · [Original release](https://github.com/Kiaelen/packing-in-disks/releases/tag/disk-squares-2026-12-28)

We bound the infimum radius for n freely rotated unit squares by the least integer cost of an oriented grid packing. At denominator M = 2^(k+1) the endpoints are sqrt(w)/M and sqrt(w)/(M-1). The upper endpoint is feasible, the lower endpoints increase weakly and a rectangular comparison bounds the cell labels. Two applications of the same packing definitions give a family at radius 3/sqrt(2) for ten tiles and a strictly separated packing at radius 2.213866846133286448840043 for eleven.

## What the eight statements establish

* [Grid bounds](https://github.com/Kiaelen/packing-in-disks/tree/23125f60cd0a4ad2f343267a744057cc35eccd2d/eleven-squares/papers/grid). The lower estimate comes from rounding in each square's own frame and shrinking by the mesh. Dilation supplies a packing at the upper estimate. The theorem dyadic proves both endpoints using the least integer cost. Theorems monotone, cutoff and error_bound give refinement, a finite range of labels and an explicit error estimate. Directions are continuous. Neither their algorithmic elimination nor the general complexity bound is formalized here.
* [Ten squares](https://github.com/Kiaelen/packing-in-disks/tree/23125f60cd0a4ad2f343267a744057cc35eccd2d/ten-squares). Theorem ten_family proves feasibility for every parameter choice in the stated family, including endpoints. Theorem ten_upper exhibits a member in the proof of the radius bound. The original construction is credited to Erich Friedman (1997).
* [Eleven squares](https://github.com/Kiaelen/packing-in-disks/tree/23125f60cd0a4ad2f343267a744057cc35eccd2d/eleven-squares). Theorem eleven_witness gives pairwise disjoint closed tiles at an exact rational radius. Theorem eleven_upper proves the infimum strictly below 2.213866846134. The arrangement is credited to Milan Kovacic (2006).

The ten- and eleven-square global lower bounds, classification and stability arguments in the papers involve additional geometry and external computations. None of those conclusions is a target of this comparison. No priority claim is made.

## Reproduction

From this directory with the pinned Lean 4.37.1 toolchain run

~~~sh
lake exe cache get
lake build +Challenge +Solution
~~~

The eight intentional holes in the independent statement module define the comparison tasks. The solution imports the proof modules only. All eight selected declarations use only propext, Classical.choice and Quot.sound in local axiom checks. The integer data in ElevenData are checked by Lean.

## Attribution

Packing Arena credits [starting coordinates](https://github.com/Darkstorme697/PackingArena-Verify/blob/5b9f3a58bb93c87f344bbee1ffcfce59f6cd5ced/data/records/squincir/11.json) to Yanis Gomes under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The new table uses the contact solution in the seventh tile's frame. Its free height was set to −0.35. The two nonzero half-angle tangents were rationalized, then the centers were projected, expanded by a factor of 1 + 10⁻²⁶ and rounded on a 10⁻²⁸ grid. See the [source notes](https://github.com/Kiaelen/packing-in-disks/tree/23125f60cd0a4ad2f343267a744057cc35eccd2d/eleven-squares/lean). The starting coordinates retain their own terms.

Kiaelen is the project author and responsible maintainer. OpenAI Codex agents derived the mathematics, developed and checked proofs and wrote the manuscripts and port. Gemini agents contributed exploration and review. No human derivation or human verification is claimed. The code and documentation of this port are under [Apache-2.0](../LICENSE). Linked papers and dependencies retain their own terms.
