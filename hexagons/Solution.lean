module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

public import HexagonFour
public import HexagonFive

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

/- The public variables are independent center and angle functions.
   In each proof development, these two values are bundled into a tile. -/
private theorem feasibleFour (n : ℕ) (o : ℝ × ℝ) (r : ℝ) :
    Feasible n o r ↔ ∃ W : Fin n → Hex4.Tile, Hex4.Packing o r W := by
  constructor
  · rintro ⟨c, θ, h⟩
    exact ⟨fun i => ⟨c i, θ i⟩, h⟩
  · rintro ⟨W, h⟩
    exact ⟨fun i => (W i).c, fun i => (W i).θ, h⟩

private theorem feasibleFive (n : ℕ) (o : ℝ × ℝ) (r : ℝ) :
    Feasible n o r ↔ ∃ W : Fin n → Hex5.Tile, Hex5.Packing o r W := by
  constructor
  · rintro ⟨c, θ, h⟩
    exact ⟨fun i => ⟨c i, θ i⟩, h⟩
  · rintro ⟨W, h⟩
    exact ⟨fun i => (W i).c, fun i => (W i).θ, h⟩

private theorem sideFour (a : ℝ) :
    Hex4.Model a true = sideOut a fourDistance := by
  let d := fourDistance
  have hx : Hex4.X a (d * cos a, d * sin a) = d := by
    simpa [Hex4.world] using Hex4.X_world a d 0
  have hy : Hex4.Y a (d * cos a, d * sin a) = 0 := by
    simpa [Hex4.world] using Hex4.Y_world a d 0
  ext p
  change Hex4.shell (Hex4.X a p - d) (Hex4.Y a p) ↔
    Hex4.shell (Hex4.X a (p - (d * cos a, d * sin a))) (Hex4.Y a (p - (d * cos a, d * sin a)))
  rw [Hex4.X_sub, Hex4.Y_sub, hx, hy, sub_zero]

/- In the frame turned back by π/6 the radial center has coordinates
   (d cos(π/6), d sin(π/6)). This puts a vertex on the outward ray. -/
private theorem vertexFour (a : ℝ) :
    Hex4.Model a false = vertexOut a (fourRadius - 1) := by
  let d := fourRadius - 1
  let b := a - π / 6
  have hx : Hex4.X b (d * cos a, d * sin a) = apothem * d := by
    calc
      _ = d * cos (a - b) := by rw [cos_sub]; unfold Hex4.X; dsimp only; ring
      _ = apothem * d := by rw [show a - b = π/6 from sub_sub_cancel a _, cos_pi_div_six]; unfold apothem; ring
  have hy : Hex4.Y b (d * cos a, d * sin a) = d / 2 := by
    calc
      _ = d * sin (a - b) := by rw [sin_sub]; unfold Hex4.Y; dsimp only; ring
      _ = d / 2 := by rw [show a - b = π/6 from sub_sub_cancel a _, sin_pi_div_six]; ring
  ext p
  change Hex4.shell (Hex4.X b p - apothem * d) (Hex4.Y b p - d / 2) ↔
    Hex4.shell (Hex4.X b (p - (d * cos a, d * sin a))) (Hex4.Y b (p - (d * cos a, d * sin a)))
  rw [Hex4.X_sub, Hex4.Y_sub, hx, hy]

private theorem radiusFive : Hex5.R = fiveRadius := Hex5.R_closed

private theorem sideFive (a : ℝ) :
    (Hex5.radial a).body = sideOut a fiveDistance := by
  change tile (Hex5.world a fiveDistance 0) a = tile (fiveDistance * cos a, fiveDistance * sin a) a
  simp [Hex5.world]

/-- Four tiles fit at the stated radius and at no smaller radius. -/
theorem least_radius_four (o : ℝ × ℝ) :
    IsLeast {r : ℝ | Feasible 4 o r} fourRadius := by
  simp only [feasibleFour]
  exact Hex4.least_radius o

/-- Exactly four tiles can be accommodated at the four-tile optimum. -/
theorem exact_capacity_four (o : ℝ × ℝ) :
    IsGreatest {n : ℕ | Feasible n o fourRadius} 4 := by
  simp only [feasibleFour]
  exact Hex4.exact_capacity o

/-- At equality, recentering and relabeling give the two opposite pairs,
with one common rotation `φ` and the indicated alternating orientations. -/
theorem unique_packing_four {o : ℝ × ℝ} {c : Fin 4 → ℝ × ℝ} {θ : Fin 4 → ℝ}
    (h : Packing o fourRadius c θ) :
    ∃ φ : ℝ, ∃ σ : Equiv.Perm (Fin 4),
      (∀ z, z ∈ tile (c (σ 0)) (θ (σ 0)) ↔ z - o ∈ sideOut φ fourDistance) ∧
      (∀ z, z ∈ tile (c (σ 1)) (θ (σ 1)) ↔ z - o ∈ vertexOut (φ - π/2) (fourRadius - 1)) ∧
      (∀ z, z ∈ tile (c (σ 2)) (θ (σ 2)) ↔ z - o ∈ sideOut (φ + π) fourDistance) ∧
      (∀ z, z ∈ tile (c (σ 3)) (θ (σ 3)) ↔ z - o ∈ vertexOut (φ + π/2) (fourRadius - 1)) := by
  have pack : Hex4.Packing o Hex4.R (fun i : Fin 4 => ⟨c i, θ i⟩) := h
  obtain ⟨φ, σ, h₀, h₁, h₂, h₃⟩ := Hex4.unique_packing pack
  rw [sideFour] at h₀ h₂
  rw [vertexFour] at h₁ h₃
  exact ⟨φ, σ, h₀, h₁, h₂, h₃⟩

/-- Five tiles fit at the stated radius and at no smaller radius. -/
theorem least_radius_five (o : ℝ × ℝ) :
    IsLeast {r : ℝ | Feasible 5 o r} fiveRadius := by
  simp only [feasibleFive]
  exact Hex5.least_radius o

/-- Exactly five tiles can be accommodated at the five-tile optimum. -/
theorem exact_capacity_five (o : ℝ × ℝ) :
    IsGreatest {n : ℕ | Feasible n o fiveRadius} 5 := by
  rw [← radiusFive]
  simp only [feasibleFive]
  exact Hex5.exact_capacity o

/-- At equality, a common rotation and a permutation identify the actual
recentered tiles with the five side-facing tiles on the regular pentagon. -/
theorem unique_packing_five {o : ℝ × ℝ} {c : Fin 5 → ℝ × ℝ} {θ : Fin 5 → ℝ}
    (h : Packing o fiveRadius c θ) :
    ∃ φ : ℝ, ∃ σ : Equiv.Perm (Fin 5), ∀ i : Fin 5, ∀ z,
      z ∈ tile (c (σ i)) (θ (σ i)) ↔ z - o ∈ sideOut (φ + 2 * π / 5 * (i.val : ℝ)) fiveDistance := by
  rw [← radiusFive] at h
  have pack : Hex5.Packing o Hex5.R (fun i : Fin 5 => ⟨c i, θ i⟩) := h
  obtain ⟨φ, σ, eq⟩ := Hex5.unique_packing pack
  refine ⟨φ, σ, fun i z => ?_⟩
  rw [← sideFive]
  exact eq i z

end
end RegularHexagons
