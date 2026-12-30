# Packing in disks · Lean proofs

[**English guide**](https://github.com/Kiaelen/packing-in-disks/blob/main/guide/README.md) · [**中文导读**](https://github.com/Kiaelen/packing-in-disks/blob/main/guide/zh.md) · [**Papers and figures**](https://github.com/Kiaelen/packing-in-disks#optimal-packings) · [**Certificates and records**](https://github.com/Kiaelen/packing-in-disks/blob/main/VERIFICATION.md#certificates-and-records) · [**Build a proof**](#build-a-proof) · [**Licence**](LICENSE)

The pieces have unit side length. Each can rotate and translate independently. They must fit in a closed disk and may touch along their boundaries. The proofs determine the smallest radius, the maximum number of pieces at that radius, and every optimal arrangement in the five cases below.

![The ten-square packing has six movable centers, eleven has one, and twelve is rigid. Four hexagons occur in opposite pairs. Five hexagon centers form a regular pentagon.](.github/packings.svg)

Gold marks the squares whose centers can vary after fixing a common frame. The dashed pentagon joins the centers of five regular hexagons.

The [historical guide](https://github.com/Kiaelen/packing-in-disks/blob/main/guide/README.md#one-through-nine) links the earlier proofs for each count from one to nine. For the mathematical ideas behind these projects, see [how the argument passes from individual tiles to pairs](https://github.com/Kiaelen/packing-in-disks/blob/main/guide/README.md#from-individual-tiles-to-pairs).

## Choose a project

The links go directly to the statements, proofs and comparison settings. Each row is a separate Lake project. The twelve-square project builds at the repository root.

| Project guide | What the comparison covers | Lean files | Configuration |
| --- | --- | --- | --- |
| [10 squares](ten/README.md) | 5 theorems · six-parameter family and variable sides | [Statements](ten/Challenge.lean) · [Proofs](ten/Solution.lean) | [Compare](ten/comparator.json) · [Provenance](ten/formalization.yaml) |
| [11 squares](eleven/README.md) | 10 theorems · exact algebraic radius, free height, stability and variable sides | [Statements](eleven/Challenge.lean) · [Proofs](eleven/Solution.lean) | [Compare](eleven/comparator.json) · [Provenance](eleven/formalization.yaml) |
| [12 squares](TwelvePort/README.md) | 6 theorems · unique cross and variable sides | [Statements](Challenge.lean) · [Proofs](Solution.lean) | [Compare](comparator.json) · [Provenance](formalization.yaml) |
| [4 and 5 regular hexagons](hexagons/README.md) | 3 theorems per case · minimum, capacity and uniqueness | [Statements](hexagons/Challenge.lean) · [Proofs](hexagons/Solution.lean) | [Compare](hexagons/comparator.json) · [Provenance](hexagons/formalization.yaml) |
| [General $n$ · dyadic grid](dyadic/README.md) | 8 theorems · grid bounds, error estimates and upper witnesses for 10 and 11 | [Statements](dyadic/Challenge.lean) · [Proofs](dyadic/Solution.lean) | [Compare](dyadic/comparator.json) · [Provenance](dyadic/formalization.yaml) |
<!-- Append new formal projects here. Public certificates and registration links belong in the companion VERIFICATION.md. -->

The [large-scale packing drafts](https://github.com/Kiaelen/packing-in-disks/tree/main/general-n-asymptotics) are separate research. The grid comparison covers the declarations listed in its configuration.

## Where to read the arguments

* **Ten squares.** The [three-inner-square exclusion](ten/THREE.md) explains the finite step. The [classification](ten/README.md) gives the exact constraints on the six moving centers.
* **Eleven squares.** Start with the [26 equations and isolating box](eleven/ElevenModel.lean), then see the two cyclic gap patterns [(2,2,4)](eleven/Proof224.md) and [(2,3,3)](eleven/Proof233.md). The [variable-side proof](eleven/VariableSides.md) handles equality in a unit disk. See the [paper comparison](https://github.com/Kiaelen/packing-in-disks/tree/main/eleven-squares/comparison) and the [build correction](eleven/README.md#reproducibility-correction) when checking an older checkout.
* **Twelve squares.** The [two radial measures](TwelvePort/README.md#why-the-bound-is-sharp) force equality square by square. [DiskScore](TwelvePort/DiskScore.lean) treats the shortest side in a unit disk.
* **Regular hexagons.** [Four tiles](hexagons/HexagonFour.lean) force a quarter turn between successive directions. [Five tiles](hexagons/HexagonFive.lean) require a sharper projection estimate.

## Build a proof

Install [Elan](https://github.com/leanprover/elan) and Git. Start from a fresh checkout and enter the directory for a single project (`ten`, `eleven`, the repository root, `hexagons` or `dyadic`). Each uses Lean 4.37.1 and its own pinned Lake manifest. For example, to check eleven squares from the repository root, run

```sh
cd eleven
lake exe cache get
lake build Solution
lake build Challenge
```

The first build downloads dependencies. For the large eleven-square build, set `LEAN_NUM_THREADS` to `1` or `2` on memory-limited machines. Build one project at a time.

**Which file proves the result?** `Challenge.lean` gives the independent questions with intentional proof placeholders. `Solution.lean` and its imports prove the selected theorems without importing the challenge. Building the solution checks the proof. A separate comparison checks that the statements and their definitions agree and restricts the allowed axioms to `propext`, `Classical.choice` and `Quot.sound`.

The optional [eleven-square adapter](adapters/ElevenArena.lean) proves equivalence with Packing Arena's open-square isometry model. It is outside the ten-theorem comparison. See the [adapter instructions](eleven/README.md#relation-to-the-open-square-formulation) and the [public verification record](https://github.com/Kiaelen/packing-in-disks/blob/main/VERIFICATION.md).

## Project roles and licence

[Kiaelen](https://github.com/Kiaelen) is the human project author and responsible maintainer. Kiaelen directed the work, requested checks and revisions, and made the publication and licensing decisions. OpenAI Codex agents developed the mathematical arguments, generated Lean proofs, performed automated checks and prepared the papers. Gemini agents contributed research, reviews, profiling and Lean proof engineering. Each project's provenance file describes the work in detail. The papers have no personal byline. No human derivation, independent human proof check, peer review or priority is claimed.

The files in this standalone repository are released under [Apache-2.0](LICENSE). The linked papers, earlier repository and external dependencies retain their existing terms.
