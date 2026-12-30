# Packing in disks

The root project covers twelve squares. A [second project](hexagons/) covers four and five regular hexagons. A [third project](dyadic/) proves grid bounds for arbitrary numbers of squares and upper bounds for ten and eleven squares. The [ten-square project](ten/) proves optimality and the full six-parameter equality family, exact capacity, and rigidity for variable side lengths. The [eleven-square project](eleven/) gives the exact minimum, an interval of inequivalent optimal packings, uniform stability, the capacity range and equality for variable sides. Each has its own statement, solution, comparison configuration and provenance.

The [eleven-square adapter](adapters/ElevenArena.lean) proves equivalence with the open-square isometry model and transfers the exact minimum. The [reproduction notes](eleven/README.md#reproducibility-correction) explain the missing dependency in the earlier snapshot and the changes to peak memory.

## Twelve freely rotated squares in a disk

[Statement](Challenge.lean) · [Proof](Solution.lean) · [Paper](https://github.com/Kiaelen/packing-in-disks/releases/download/twelve-squares-v1.0.0/Twelve-Squares.pdf) · [Provenance](formalization.yaml)

Twelve closed unit squares with disjoint interiors fit in a closed Euclidean disk of radius $\sqrt{5}$. No smaller radius is possible. For **every** choice of the disk center, the only way to attain this radius, up to a common rotation and relabelling, is to remove the four corners of a four-by-four array. A thirteenth square cannot fit.

```text
  □ □
□ □ □ □
□ □ □ □
  □ □
```

Erich Friedman found [this arrangement](https://erich-friedman.github.io/packing/squincir/) in 1997. The mathematical work here is the proof of optimality, the equality analysis and the capacity bound. The last three statements treat the variable-side problem suggested by [MinMax Arena P05](https://minmaxarena.com/en/problems/tilted-squares-in-circle/p05-n12-v2).

## Six statements to check

All coordinates are real. Write $d$ for the disk center. A square may translate and rotate independently of every other square. Containment includes the whole boundary. Only intersections of **interiors** are forbidden.

| Declaration in `DiskSquares` | Meaning |
| --- | --- |
| `leastRadius` | Among disks about $d$ that admit twelve unit squares, the least radius is $\sqrt{5}$. This includes existence at that radius. |
| `rigidity` | In every such packing at equality, subtracting $d$ and applying one rotation identifies the closed and open squares with the specified cells under the same permutation. |
| `capacity` | Among all finite counts feasible at radius $\sqrt{5}$, the greatest is twelve. Each count has its own unrestricted centers and angles. |
| `greatestSide` | In a disk of radius one, the greatest positive lower bound achievable simultaneously for the twelve side lengths is $\sqrt{5}/5=1/\sqrt{5}$. |
| `equalSides` | At this optimum all twelve squared side lengths are $1/5$. |
| `scaledRigidity` | Recenter an optimal variable-size layout, enlarge by $\sqrt{5}$ and rotate. The closed sets and interiors agree with the same standard array after relabelling. |

The code uses pairs of real coordinates. The function `turn` changes to axes parallel to a square's sides. The reference centers are one half of the entries of `grid`. In the variable-size model a half-edge $u$ gives squared side $4\|u\|^2$. The two projection tests use $u$ and its quarter turn. The common bound $s>0$ rules out zero vectors. Maximizing $s$ gives exactly the maximum of the shortest side because each layout has twelve members. The statements concern geometric sets. A quarter turn can change an angle parameter without changing a square.

## Why the bound is sharp

Work at the proposed radius. For each square use its own axes, reflect and interchange them as necessary, and write its center relative to the disk center as $(x,y)$ with $0\leq y\leq x$. Its farthest vertex gives $(x+1/2)^2+(y+1/2)^2\leq5$. Call the square inner if $x^2+y^2\leq1$.

1. Weighted arc lengths on concentric circles give a counting inequality. If at most three of twelve squares were inner, the sum would exceed the available mass.
2. A second radial measure combines arcs and disk areas with nonnegative net density. On inner squares its least score $\alpha$ occurs only at $(1/2,1/2)$. On outer squares its least score $\beta$ occurs only at $(3/2,1/2)$, and $\alpha>\beta$. The reference array covers the support, so the total mass is $4\alpha+8\beta$. Adding the twelve lower bounds forces equality in every term and exactly four inner squares.
3. Each outer square has a vertex at distance $\sqrt{5}$. The four inner squares meet at the disk center and fill a two-by-two block. The nearest vertex of each outer square must be a side midpoint of that block. The eight available positions are all occupied. If thirteen squares fit, deleting any one of them would always leave exactly four inner squares, which is impossible.
4. For unequal sizes inscribe squares of the common lower size and rescale. A strictly larger original square would let its inscribed square slide a positive distance at equality, contradicting the discrete choices of center coordinates in its own frame.

The analytic and geometric arguments are in [Core](TwelvePort/Core.lean). [Arithmetic](TwelvePort/Arithmetic.lean) supplies fixed-point operations used in explicit subdivision trees. The [counting](TwelvePort/ProofA.lean), [planar](TwelvePort/ProofC.lean) and [boundary](TwelvePort/ProofE.lean) trees contain 3,127, 2,719 and 284 checked leaves respectively, in 59 source modules. [Theorem](TwelvePort/Theorem.lean) combines them, [DiskScore](TwelvePort/DiskScore.lean) proves the variable-size statements, and [Solution](Solution.lean) presents all six claims in the standalone coordinate model. The inequalities and their extension from boxes to points are proved in Lean. No Python process or external numerical oracle is needed to check them.

## Reproduce the comparison

Use Elan and Git with the pinned Lean 4.37.1 toolchain and [Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). Run the following commands from this directory.

```sh
lake exe cache get
lake build +Challenge +Solution
```

The first build is substantial. On a memory-constrained machine set `LEAN_NUM_THREADS=1`. The independent statement file imports only Mathlib. Its six deliberate proof holes are questions for Comparator. The solution imports the proof library and has no dependency on that question file. All six local axiom reports list exactly `propext`, `Classical.choice` and `Quot.sound`.

The [comparison configuration](comparator.json) selects exactly the six declarations above. The manual [full preflight](.github/workflows/palomar.yml) calls Palomar's read-only verification workflow at a pinned revision. A preflight, a registry entry and human peer review are distinct stages. The [earlier release](https://github.com/Kiaelen/packing-in-disks/releases/tag/twelve-squares-v1.0.0) includes the paper, a Lean 4.24.0 version, separate Python cross-checks and checksums. [Prior work](https://github.com/Kiaelen/packing-in-disks/blob/39000e7031b4ec0f16766cced1cc7c1859e17400/PRIOR-WORK.md) describes earlier constructions and formalizations. No claim of priority is made.

## Project roles and licence

[Kiaelen](https://github.com/Kiaelen) is the human project author and responsible maintainer. Kiaelen initiated and directed the work, requested independent checks and revisions, and made the publication and licensing decisions. OpenAI Codex agents developed the mathematical arguments, generated the Lean proofs, performed automated checks and prepared the paper and this port. A separate AI-assisted audit prompted revisions to the numerical exposition and the variable-size theorem. No human derivation, independent human proof check or peer review is claimed. The linked manuscript has no personal byline.

The files in this standalone repository are released under [Apache-2.0](LICENSE). The linked papers, earlier repository and external dependencies retain their existing terms.
