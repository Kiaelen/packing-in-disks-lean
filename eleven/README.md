# Eleven freely rotated squares in a disk

[Statement](Challenge.lean) · [Solution](Solution.lean) · [Original paper](https://github.com/Kiaelen/packing-in-disks/blob/23125f60cd0a4ad2f343267a744057cc35eccd2d/eleven-squares/papers/eleven/main.pdf) · [Updated paper and comparison](https://github.com/Kiaelen/packing-in-disks/tree/main/eleven-squares) · [Provenance](formalization.yaml)

Eleven unit squares with disjoint interiors need a disk of radius

$$
 R = 2.213866846133286448840042886874505350034675067281832371153615\ldots.
$$

The optimum is attained. There is **one free height**. Up to rotations, reflections and relabelling, the other ten squares and the horizontal coordinate of the seventh are fixed. Every allowed height works, and distinct allowed heights give inequivalent packings.

The last displayed digit is a truncation. For an exact definition, use the 26 quadratic or linear equations in `ElevenRoot.Contacts` and the rational box in `ElevenRoot.Enclosed`. The box contains exactly one solution $t$. The minimum is $t_{25}$. In the frame of square seven its center is $(t_{12},h)$ and its height ranges over the closed interval

$$
 t_{11}+1 \le h \le t_{14}+\frac{-t_{24}(t_{13}-t_{12})-(1-t_{24}+t_{23})/2}{t_{23}}.
$$

The interval is nondegenerate. Its lower endpoint lies strictly between $-0.40$ and $-0.39$, its upper endpoint strictly between $-0.32$ and $-0.31$.

## What to check

[Challenge.lean](Challenge.lean) gives the complete problem and the statements being compared. It imports only Mathlib. The proof placeholders in that file belong to the comparison protocol. The proof in [Solution.lean](Solution.lean) and its imports does not depend on the challenge. All numerical data used for the theorems appear inside the Lean source. Verification uses no Python or C++ computation, solver, numerical library, native evaluation axiom, or external certificate file.

Each pose has an independently chosen unit vector $(u,v)$ and uses $(-v,u)$ for the other axis. The two coordinates of its center are expressed in that frame. The packing condition checks **every point** of the closed squares and permits contact of boundaries. Congruence compares open interiors pointwise, so a change of frame by a quarter turn at an individual tile has no effect.

| Theorem in `ElevenDisk` | Conclusion |
| --- | --- |
| `isolated` | Existence and uniqueness in the stated rational box |
| `minimum` | An attained infimum and strict decimal bounds separated by $10^{-60}$ |
| `exact_radius` | Equivalence between being the minimum and the polynomial description |
| `classification` | Both directions of the extremal classification with arbitrary initial poses |
| `slider` | The full feasible height interval, including both endpoints |
| `distinct` | Two allowed heights give congruent packings only if they agree |
| `stability` | Uniform bounds on translations, rotations and slider overrun for $R\le r\le 2.21386685$ |
| `capacity` | The maximum number is eleven exactly for $R\le r<\sqrt5$ |
| `largest_minimum` | Among independent positive side lengths in the unit disk, the largest shortest side is $1/R$ |
| `equality` | All sides must be $1/R$ at equality and the rescaled poses form an optimal unit packing |

## How the proof fits together

1. [QRoot](QRoot.lean) proves existence by a contraction on a rational box. The integer approximate inverse does not need an externally certified determinant. [QSlider](QSlider.lean) checks feasibility and both bounds on the free height.
2. [ElevenThree](ElevenThree.lean) proves that for radii at most $2.214$ there are exactly three centers strictly inside the unit disk. The other eight lie in the gaps between successive inner centers, with cyclic counts $(2,2,4)$ or $(2,3,3)$ up to symmetry.
3. [Eleven224](Eleven224.lean) excludes $(2,2,4)$ up to $2.21386685$. Two paths use the same four squares. Keeping this common part in both bounds lets a comparison of the paths close the branch. See the [transfer argument](Proof224.md).
4. [Eleven233](Eleven233.lean) reduces every remaining packing to the same local coordinate neighborhood. The checks subdivide ranges of a transverse coordinate, bound angular gaps and add inequalities with nonnegative multipliers. [The proof guide](Proof233.md) identifies the tests and the closed covers.
5. [ElevenLink](ElevenLink.lean) changes from the global geometric description to deviations in the seventh frame. At the exact radius [LocalEleven](LocalEleven.lean) forces all 31 constrained deviations to vanish. The seventh height remains free. [ElevenGlobal](ElevenGlobal.lean) assembles the minimum and the classification.
6. [ElevenStable](ElevenStable.lean) and [AffineCover](AffineCover.lean) give a quantitative estimate. Set $\Delta=(r^2-R^2)/(2R)$. In a common frame each constrained center coordinate and angle changes by at most $201\Delta$ and the height of the seventh tile lies within $402\Delta$ of its feasible interval. These estimates imply the bounds $384\Delta$ and $960\Delta$ in the paper.
7. [ElevenCapacity](ElevenCapacity.lean) uses the included twelve-square lower bound. [ElevenMixed](ElevenMixed.lean) uses local rigidity to rule out increasing any individual side at equality. See [the scaling argument](VariableSides.md).

The linked paper gives an earlier computer-assisted proof. It uses a 31-window computation and a separate Lean upper bound. The present formalization supplies a different lower-bound certificate and verifies its own geometric reductions in Lean.

## Reproduce

Use this directory as the project root. The toolchain and Mathlib version are pinned to v4.37.1. Run the following from a fresh checkout.

```sh
lake exe cache get
LEAN_NUM_THREADS=2 lake build Challenge Solution
```

The full proof is large. Reduce concurrency on memory-limited machines. The arguments are independent of the generated object files. For an audit of dependencies, import only `Solution` in a fresh file and use `#print axioms` on each named theorem. [comparator.json](comparator.json) records the target list and permitted axioms. A build of the statement alone only checks that the questions are well formed.

### Reproducibility correction

The earlier [snapshot](https://github.com/Kiaelen/packing-in-disks-lean/tree/50b984db49143ef48a61d706a98c2265a2c8b8fa/eleven) omitted an arc lemma because two development files had the same module name. Cached objects masked that error. A clean checkout needs both [ElevenTipMixed](ElevenTipMixed.lean), for the partial arc estimate, and [ElevenMixed](ElevenMixed.lean), for equality with varying side lengths. The earlier [hosted check](https://github.com/Kiaelen/packing-in-disks-lean/actions/runs/52489113352) separately exhausted memory during the build.

This revision includes both modules. The largest finite checks now use smaller proofs with explicit composition lemmas. Several groups of checks also run sequentially within each module. The statements and the ten names in `comparator.json` are unchanged. Start with a fresh checkout to avoid mixing build artifacts from the two versions.

In [the next snapshot](https://github.com/Kiaelen/packing-in-disks-lean/tree/579a4dd6aa9cbf6ebd65889c6bfc2a606d62e464/eleven), the solution built, but the local Lake export comparison failed at `ElevenRoot.top`. Compiling the definitions in separate files gave different names to auxiliary proofs for numerals and finite indices. The same issue affected `ElevenRoot.CloseTo`. The solution now imports [ElevenModel](ElevenModel.lean), whose contents are exactly the definition section of the independent challenge. It has no theorem statements from the challenge and imports only Mathlib. This keeps the generated names identical without changing the problem, the ten proofs in `Solution.lean` or the comparison settings.

### Relation to the open-square formulation

The [isometry adapter](../adapters/ElevenArena.lean) proves that the frame model and the open-square definition in Packing Arena give the same feasible radii. It transfers the exact minimum and a 60-place lower bound. This optional file is outside the ten-theorem comparison. Running it locally does not issue an Arena certificate.

After building this project, run the following from this directory.

```sh
lake env lean -R .. ../adapters/ElevenArena.lean
```

## Attribution

Milan Kovacic found the arrangement in 2006. Packing Arena credits its [starting coordinates](https://github.com/Darkstorme697/PackingArena-Verify/blob/5b9f3a58bb93c87f344bbee1ffcfce59f6cd5ced/data/records/squincir/11.json) to Yanis Gomes under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The model here uses a frame fixed to the seventh square. The new integer seed comes from refining the contact equations. A separate exact arithmetic proof checks its enclosure and the full feasible interval. The starting data retain their own license.

This project reuses the [twelve-square development](../TwelvePort/) and the geometry of the [grid project](../dyadic/). The earlier grid witness has an independent strict upper bound. No claim of priority or human peer review is made here.

Kiaelen is the human project author and responsible maintainer. OpenAI Codex agents developed and formalized the mathematical arguments, produced the certificate data and wrote the documentation. Gemini agents contributed research, independent checks, build profiling and Lean proofs that split large finite checks into smaller steps. No human proof check is claimed. This Lean project and its documentation are under the repository's [Apache-2.0 license](../LICENSE). The linked paper and third-party material retain their own terms.
