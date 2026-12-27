# Four and five regular hexagons in a disk

[Statements](Challenge.lean) · [Proofs](Solution.lean) · [Provenance](formalization.yaml) · [Paper for four](https://github.com/Kiaelen/packing-in-disks/blob/39000e7031b4ec0f16766cced1cc7c1859e17400/four-hexagons/paper/main.pdf) · [Paper for five](https://github.com/Kiaelen/packing-in-disks/blob/39000e7031b4ec0f16766cced1cc7c1859e17400/five-hexagons/paper/main.pdf)

A regular hexagon of side one is cut out by three pairs of supporting lines at distance $\sqrt{3}/2$ from its center. In its own frame the vertices are $(0,\pm 1)$ and $(\pm\sqrt{3}/2,\pm 1/2)$, with independent signs. Each tile has any center and any angle. Every point of each closed tile must lie in a closed Euclidean disk. Topological interiors must be disjoint, so the boundaries may touch.

[Erich Friedman's catalogue](https://erich-friedman.github.io/packing/hexincir/) credits both constructions to Maurizio Morandi in March 2026. The matching lower bounds, capacity and equality analysis are the subject of this project.

## Four tiles

Write $R_4=(21-\sqrt{145})/4$.

* `least_radius_four` proves that $R_4$ is achievable and minimal for four tiles.
* `exact_capacity_four` proves that the disk of that radius holds at most four, and four fit.
* `unique_packing_four` identifies the four closed sets after recentering, rotating and relabelling. Two opposite centers have distance $\sqrt{3}(3-R_4)$ from the disk center and a side normal pointing outwards. The other two centers lie on the perpendicular diameter at distance $R_4-1$, with a vertex facing outwards.

[HexagonFour](HexagonFour.lean) assigns each tile a direction and bounds the minimum projection onto a separating normal. The resulting angular gap is at least a quarter turn. Four tiles force equality around the circle. The equality conditions give the alternating distances and the orientations.

## Five tiles

Write $R_5=\sqrt{7/2+\sqrt{5}/10+\sqrt{3+6/\sqrt{5}}}$.

* `least_radius_five` proves that $R_5$ is achievable and minimal for five tiles.
* `exact_capacity_five` proves that the disk of that radius holds at most five, and five fit.
* `unique_packing_five` identifies the five closed sets up to a common rotation and relabelling after recentering. Their centers form a regular pentagon on a circle of radius $\sqrt{3}/2+\cot(\pi/5)/2$. A side normal of each tile points radially outwards.

[HexagonFive](HexagonFive.lean) replaces the linear projection estimate by a piecewise trigonometric bound. Separating normals force an angular gap of at least $2\pi/5$. The proof reduces the estimates to finitely many endpoints and seventeen polynomial certificates. All inequalities used by the selected theorems are proved in Lean. Both classifications concern the point sets and allow the equivalent angle choices given by hexagonal symmetry.

## Check both results

From this directory, with Elan and Git installed, run

```sh
lake exe cache get
lake build +Challenge +Solution
```

This project uses Lean 4.37.1 and Mathlib commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The six intentional holes in `Challenge.lean` delimit the questions. The proved declarations in `Solution.lean` import only the proof modules and their dependencies. Local axiom checks returned `propext`, `Classical.choice` and `Quot.sound` for each declaration in [comparator.json](comparator.json). [Packing Arena certificates](https://github.com/Kiaelen/packing-in-disks/blob/bbd37ade16760e1976b0ef8d8b8a19c9ed1224d5/arena/README.md#certificates) cover the two least radii in another model. This comparison also asks for both capacities and both rigidity results.

Kiaelen is the human project author and maintainer, responsible for initiating, directing and releasing the project. OpenAI Codex agents developed the proofs and manuscripts, performed the technical checks and ported the code. The manuscripts have no personal byline. No human verification, peer review or priority claim is made. The [repository licence](../LICENSE) is Apache-2.0. The linked manuscripts and earlier source repository retain their existing terms.

