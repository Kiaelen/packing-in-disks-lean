# Ten freely rotated squares in a disk

[Statement](Challenge.lean) · [Solution](Solution.lean) · [Paper](https://github.com/Kiaelen/packing-in-disks/blob/23125f60cd0a4ad2f343267a744057cc35eccd2d/ten-squares/paper/main.pdf) · [Provenance](formalization.yaml) · [Three-square exclusion](THREE.md)

The smallest radius of a closed disk that contains ten unit squares with disjoint interiors is $3/\sqrt{2}$. At this radius every packing has parallel sides. Four corners are fixed after one rotation. Six other centers can move.

```text
 (-1,1)       (0,a)         (1,1)

 (t,0)     (u,0)     (v,0)     (w,0)

 (-1,-1)      (0,-b)        (1,-1)
```

Put $L=(\sqrt{17}-1)/2$. Both $a$ and $b$ lie in $[1,L]$. The four numbers $t,u,v,w$ lie in $[-L,L]$ in that order, with each successive gap at least one. Every choice satisfying these inequalities works.

## What to check

[Challenge.lean](Challenge.lean) uses real center coordinates in the original plane, real angles and positive side lengths. The disk is centered at the origin. Contact is allowed. The statements involve no numerical tolerance, angle grid, or presumed contact graph.

| Declaration in `TenDisk` | Conclusion |
| --- | --- |
| `minimum` | The minimum radius for ten unit squares is $3/\sqrt{2}$, including attainment. |
| `capacity` | Ten is the greatest possible number of unit squares at that radius. |
| `classification` | The six-parameter family gives exactly all equality cases up to rotation and relabelling. |
| `largest_minimum` | In a unit disk, the greatest achievable shortest side for ten squares is $\sqrt{2}/3$. |
| `equality` | Even if side lengths vary, all ten are equal at the maximum, and the configurations are precisely the scaled family. |

## Why the finite checks cover arbitrary angles

For a tile, write $a,b$ for the center coordinates **in its own frame**. Let $I$ count tiles with $a^2+b^2<1$, and $K$ count those among them with $\max(|a|,|b|)<0.80657$. Eleven weighted arc measures give

$$67000n+66300I+21600K\le999999.$$

Each of the other $n-K$ tiles cuts an arc at least $\pi/4$ wide on the circle of radius $\sqrt{1+\sqrt{2}/2}$. Since $n-K\le8$, taking $n\ge11$ would require a budget of at least $1,000,700$. This proves the upper bound on capacity. At $n=10$ it leaves two cases.

* For $K=2$ the eight arcs exhaust the circle. The direction and equality lemmas force the four corners and four axial squares. Chord inequalities then force the orientations of the two remaining squares. A corner already rules out a smaller radius.
* For $I=K=3$ a marker at the midpoint of a $45^\circ$ subarc suffices for each outer tile. Separating axes give forbidden marker intervals. A phase fixed before subdivision preserves the marker counts down the tree. The twelve cyclic count cases close by directed angle inequalities. The [proof guide](THREE.md) gives the cut convention and certificate sizes.

The Lean proof uses a narrow-tile contribution of $154900$ in the displayed normalization, slightly weaker than the paper's $155200$. The sum still suffices. The marker argument replaces the paper's larger enumeration. The proof checks the full range of each occupied box and covers both children of every split. Integer indices on angles specify certified inequalities for real intervals.

## Reproduction

From the `ten` directory with [Elan](https://github.com/leanprover/elan) installed, use the committed Lean 4.37.1 toolchain and Lake manifest.

```sh
lake exe cache get
lake build Solution
lake build Challenge
```

`Solution` builds independently of `Challenge`. The five placeholders in `Challenge` are for statement comparison only. The proof build requires no external search, network service or certificate file after fetching dependencies. `comparator.json` selects all five results. To inspect their dependencies after the build, put the following commands in a temporary Lean file and run `lake env lean` on it.

```lean
import Solution
#print axioms TenDisk.minimum
#print axioms TenDisk.capacity
#print axioms TenDisk.classification
#print axioms TenDisk.largest_minimum
#print axioms TenDisk.equality
```

All five reports contain only `propext`, `Classical.choice` and `Quot.sound`. No native evaluation is a proof premise. The optional [generators](generators/) propose the witness data for the three-square exclusion. They are outside the proof build.

## Reading the proof

| Modules | Purpose |
| --- | --- |
| `TenDefinition`, `TenBridge`, `Solution` | Public formulation, conversion between world coordinates and local frames, final statements |
| `DiskGeometry`, `HitBridge`, `TenMeasure` | Angular measure, agreement at the boundary, weighted count |
| `AutoCert`, `NarrowS*`, `InnerTree`, `AnyTree`, `MeasureComplete` | Eleven-circle interval checks |
| `TenArc*`, `TenEight`, `TenCapacity`, `TenReduction` | Arc widths, equality, cyclic order, capacity and reduction |
| `Corners`, `Tilt`, `Arms`, `Row`, `TenFamily`, `TenScale`, `TenMixed` | Rigidity, six parameters, scaling, obstruction to enlargement |
| `DiskTrig`, `Three*`, `TenMarker`, `TenSupport` | Separating axes and exhaustive three-square certificates |

## Credits and scope

Erich Friedman recorded the construction in 1997. [T.-A. Vu-Le's research notes](https://github.com/vltanh/lean4-squares-in-circles/pull/12) include earlier center and arc reductions and a classification with four corners prescribed. [MinMax Arena](https://minmaxarena.com/en/problems/tilted-squares-in-circle/p05-n10-v2) records the continuous optimum and credits the original construction. This project makes no priority claim.

The earlier [grid project](../dyadic/) gave the construction. This project proves necessity as well. It reuses the angular geometry of the [twelve-square development](../TwelvePort/) and the construction from the grid project. No result for eleven squares is assumed.

Kiaelen is the project author and responsible maintainer. OpenAI Codex agents derived and formalized the arguments, generated and verified certificates, and wrote this documentation. Gemini agents contributed mathematical exploration, review, and the automated weighted-measure verifier. No human proof check is claimed here. This Lean project and its accompanying documentation are covered by the repository's [Apache-2.0 license](../LICENSE). The linked papers and third-party material retain their own terms.
