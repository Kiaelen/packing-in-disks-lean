module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
# Four and five unit regular hexagons in a disk

The disk center is arbitrary. Each closed regular hexagon has side length one,
its own center and its own rotation angle. Boundary contact is allowed.
We determine the least radius for each number of tiles, the maximum number
at that radius, and every optimal arrangement as a family of point sets.

For four tiles the centers lie on two perpendicular diameters. The two
opposite pairs face outward with sides and vertices respectively. For five
tiles the centers form a regular pentagon and all five face outward with
sides. A single angle and a permutation suffice in each classification.
Erich Friedman's packing catalogue credits both arrangements to Maurizio
Morandi. The results below include the matching bounds and rigidity.
-/

namespace RegularHexagons
open Real
noncomputable section

/-- Distance from the center of a unit regular hexagon to a side. -/
def apothem : ℝ := √3 / 2

/-- The closed hexagon cut out by three pairs of parallel supporting lines.
Its vertices are (0, ±1) and (±√3/2, ±1/2), with independent signs. -/
def inHexagon (x y : ℝ) : Prop :=
  |x| ≤ apothem ∧ |x / 2 + apothem * y| ≤ apothem ∧ |x / 2 - apothem * y| ≤ apothem

/-- The closed tile at center `c`, rotated counterclockwise through `θ` radians.
Membership uses the inverse rotation of the displacement from the center. -/
def tile (c : ℝ × ℝ) (θ : ℝ) : Set (ℝ × ℝ) :=
  {p | inHexagon ((p - c).1 * cos θ + (p - c).2 * sin θ)
    (-(p - c).1 * sin θ + (p - c).2 * cos θ)}

/-- The tiles lie in the closed disk of center `o` and nonnegative radius `r`.
Their topological interiors are pairwise disjoint. -/
def Packing {n : ℕ} (o : ℝ × ℝ) (r : ℝ) (c : Fin n → ℝ × ℝ) (θ : Fin n → ℝ) : Prop :=
  0 ≤ r ∧
  (∀ i, ∀ z ∈ tile (c i) (θ i), (z.1 - o.1)^2 + (z.2 - o.2)^2 ≤ r^2) ∧
  ∀ i j, i ≠ j → Disjoint (interior (tile (c i) (θ i))) (interior (tile (c j) (θ j)))

/-- Existence of a packing of `n` tiles with independent centers and angles. -/
def Feasible (n : ℕ) (o : ℝ × ℝ) (r : ℝ) : Prop :=
  ∃ c : Fin n → ℝ × ℝ, ∃ θ : Fin n → ℝ, Packing o r c θ

/-- Optimal container radius for four tiles. -/
def fourRadius : ℝ := (21 - √145) / 4

/-- Optimal container radius for five tiles. -/
def fiveRadius : ℝ := √(7 / 2 + √5 / 10 + √(3 + 6 / √5))

/-- Distance of the side-facing pair from the disk center in the four-tile model. -/
def fourDistance : ℝ := 2 * apothem * (3 - fourRadius)

/-- Circumradius of the pentagon of centers in the five-tile model. -/
def fiveDistance : ℝ := apothem + 1 / (2 * sin (π / 5)) * cos (π / 5)

/-- Tile at polar coordinates `(d, a)` with an outward side normal along the ray. -/
def sideOut (a d : ℝ) : Set (ℝ × ℝ) := tile (d * cos a, d * sin a) a

/-- Tile at polar coordinates `(d, a)` with a vertex pointing along the ray. -/
def vertexOut (a d : ℝ) : Set (ℝ × ℝ) := tile (d * cos a, d * sin a) (a - π / 6)

/-- Four tiles fit at the stated radius and at no smaller radius. -/
theorem least_radius_four (o : ℝ × ℝ) :
    IsLeast {r : ℝ | Feasible 4 o r} fourRadius := by
  sorry

/-- Exactly four tiles can be accommodated at the four-tile optimum. -/
theorem exact_capacity_four (o : ℝ × ℝ) :
    IsGreatest {n : ℕ | Feasible n o fourRadius} 4 := by
  sorry

/-- At equality, recentering and relabeling give the two opposite pairs,
with one common rotation `φ` and the indicated alternating orientations. -/
theorem unique_packing_four {o : ℝ × ℝ} {c : Fin 4 → ℝ × ℝ} {θ : Fin 4 → ℝ}
    (h : Packing o fourRadius c θ) :
    ∃ φ : ℝ, ∃ σ : Equiv.Perm (Fin 4),
      (∀ z, z ∈ tile (c (σ 0)) (θ (σ 0)) ↔ z - o ∈ sideOut φ fourDistance) ∧
      (∀ z, z ∈ tile (c (σ 1)) (θ (σ 1)) ↔ z - o ∈ vertexOut (φ - π/2) (fourRadius - 1)) ∧
      (∀ z, z ∈ tile (c (σ 2)) (θ (σ 2)) ↔ z - o ∈ sideOut (φ + π) fourDistance) ∧
      (∀ z, z ∈ tile (c (σ 3)) (θ (σ 3)) ↔ z - o ∈ vertexOut (φ + π/2) (fourRadius - 1)) := by
  sorry

/-- Five tiles fit at the stated radius and at no smaller radius. -/
theorem least_radius_five (o : ℝ × ℝ) :
    IsLeast {r : ℝ | Feasible 5 o r} fiveRadius := by
  sorry

/-- Exactly five tiles can be accommodated at the five-tile optimum. -/
theorem exact_capacity_five (o : ℝ × ℝ) :
    IsGreatest {n : ℕ | Feasible n o fiveRadius} 5 := by
  sorry

/-- At equality, a common rotation and a permutation identify the actual
recentered tiles with the five side-facing tiles on the regular pentagon. -/
theorem unique_packing_five {o : ℝ × ℝ} {c : Fin 5 → ℝ × ℝ} {θ : Fin 5 → ℝ}
    (h : Packing o fiveRadius c θ) :
    ∃ φ : ℝ, ∃ σ : Equiv.Perm (Fin 5), ∀ i : Fin 5, ∀ z,
      z ∈ tile (c (σ i)) (θ (σ i)) ↔ z - o ∈ sideOut (φ + 2 * π / 5 * (i.val : ℝ)) fiveDistance := by
  sorry

end
end RegularHexagons
