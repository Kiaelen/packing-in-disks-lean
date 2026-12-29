# Reducing the two, three, three branch

[Eleven233](Eleven233.lean) proves `ElevenPilot.Clearing.all233`. The target [Reduce233](ElevenAssembly.lean) is quantified over every configuration with this cyclic pattern and squared radius at most $2.21386685^2$. It gives one of two orientations and a simultaneous bound on all eleven squares. This is the input to local rigidity and stability.

## From paths to coordinates

Number the eight sites used for the central tests as $T,O_2,O_3,O_4,O_5,O_6,G,U$ with $G=O_7$. Each site has its own frame angle and two center coordinates $a,b$ in that frame. The path estimates keep bounds on the angle consumed by the omitted portions of the cycle. The two paths must describe the same end squares. The inequalities therefore share endpoint coordinates and put simultaneous constraints on the angular budget. [ClearingBands](ClearingBands.lean) reconstructs the hypotheses for either orientation.

The interval reductions operate on **real** positions and angles. One unit in the encoded boxes is $10^{-6}$. A coordinate between consecutive integer endpoints is still covered. Every split retains both closed children, including the common face. A reduction from box A to B means that any configuration meeting the geometric hypotheses and lying in A must also lie in B.

## Checking a branch

A pair of disjoint interiors has at least one separating direction among the eight signed edge normals of its two squares. The proof bounds projected support over an entire angle interval. Bounds for a path may be used only on their certified domains. A successful check gives linear inequalities satisfied by any packing under consideration.

[ClearingCases](ClearingCases.lean) contracts the input box twice before each case test. A leaf may prove that the box is empty, that it is contained in the target, or that no packing can lie there. For the last test, `Clash.deny` uses covering polygons and a nonnegative combination of admitted inequalities. Feasibility would give a nonnegative value. A sum of maxima over the individual panels is an upper bound on that value. A strictly negative integer upper bound proves the contradiction. Rounding and polygon containment are checked as part of the implication. An unsuccessful check yields no geometric information.

## Covering the transverse coordinate

Write $w=-T.b$ and $y=O_5.b$. The initial restrictions include $w\ge0.36$. The table uses closed intervals and records the module that proves the needed implication.

| Range of $w$ | Further condition | Module |
| --- | --- | --- |
| $w\ge0.56$ | All $y$ | [ClearingTop](ClearingTop.lean) |
| $[0.52,0.56]$ | $y\le-1.06$ | [ClearingWarmA](ClearingWarmA.lean) |
| $[0.47,0.52]$ | $y\le-1.06$ | [ClearingWarmB](ClearingWarmB.lean) |
| $[0.47,0.56]$ | $y\ge-1.06$ | [ClearingWarmC](ClearingWarmC.lean) |
| $[0.44,0.47]$ | $y\le-1.06$ | [ClearingCoolA](ClearingCoolA.lean) |
| $[0.41,0.44]$ | $y\le-1.06$ | [ClearingCoolB](ClearingCoolB.lean) |
| $[0.41,0.47]$ | $y\ge-1.06$ | [ClearingCoolC](ClearingCoolC.lean) |
| $[0.36,0.41]$ | All $y$ | [ClearingCold](ClearingCold.lean) |

For the lowest interval two trees start on opposite sides of the same cut in $y$. Together they contain 117 further binary splits, 163 contractions and 119 terminal contradictions. The intermediate bounds yield 1,023 constraints on individual coordinates. The leaf checks need 119 strictly negative maxima. The conclusion of `Cold.Witness.low` holds for any target box, since this lower band is impossible.

## Returning to the eleven squares

The preceding tests constrain four central sites. [ClearingLanesBridge](ClearingLanesBridge.lean) propagates the bounds to all eight sites simultaneously. After a split on $G.b$ at $0.29$, the two remaining branches feed a common sequence of tighter bounds. [ClearingBands](ClearingBands.lean) obtains the final coordinate and path estimates for both orientations.

The change of frame in [ElevenFramesMap](ElevenFramesMap.lean) also fixes labels and quarter turns. [ElevenLink](ElevenLink.lean) verifies the resulting physical squares pointwise. Its neighborhood bounds horizontal and vertical displacements and sines of relative angle changes by $1/32$, with nonnegative relative cosines. The comparison board uses the actual height of square seven. Its height restriction is deduced separately from the neighboring squares. No symmetry or contact assumption on a competing packing is needed.
