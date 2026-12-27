module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import TwelvePort.DiskScore

@[expose] public section
noncomputable section

/-!
# Twelve freely rotated squares in a disk

Points are pairs of real Euclidean coordinates. Subtraction and zero are
componentwise. All center, angle and half-edge parameters may vary independently.
Each pair of interiors must be disjoint, so boundary contact is permitted.
-/

namespace DiskSquares
open Real

/-- Squared Euclidean length. -/
def sq (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2 ^ 2

/-- Coordinates after rotation by minus θ about the origin. -/
def turn (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * cos θ + p.2 * sin θ, p.2 * cos θ - p.1 * sin θ)

/-- Membership in the closed unit square about c with side direction θ. -/
def closedUnit (c : ℝ × ℝ) (θ : ℝ) (p : ℝ × ℝ) : Prop :=
  |(turn θ (p-c)).1| ≤ 1/2 ∧ |(turn θ (p-c)).2| ≤ 1/2

/-- Membership in the interior of the same unit square. -/
def openUnit (c : ℝ × ℝ) (θ : ℝ) (p : ℝ × ℝ) : Prop :=
  |(turn θ (p-c)).1| < 1/2 ∧ |(turn θ (p-c)).2| < 1/2

/-- All n closed unit squares lie in the closed disk of center d and radius r,
and their interiors are pairwise disjoint. -/
def packs {n : ℕ} (d : ℝ × ℝ) (r : ℝ) (c : Fin n → ℝ × ℝ) (θ : Fin n → ℝ) : Prop :=
  0 ≤ r ∧
  (∀ i z, closedUnit (c i) (θ i) z → sq (z-d) ≤ r^2) ∧
  ∀ i j, i ≠ j → ∀ z, openUnit (c i) (θ i) z → ¬ openUnit (c j) (θ j) z

/-- Doubled centers of the four-by-four array with the four corners removed. -/
def grid : Fin 12 → ℤ × ℤ :=
  ![(-3,-1), (-3,1), (-1,-3), (-1,-1), (-1,1), (-1,3),
    (1,-3), (1,-1), (1,1), (1,3), (3,-1), (3,1)]

/-- The closed, axis-parallel unit cell at half the indicated grid coordinates. -/
def cell (i : Fin 12) (p : ℝ × ℝ) : Prop :=
  |p.1 - (grid i).1 / (2:ℝ)| ≤ 1/2 ∧ |p.2 - (grid i).2 / (2:ℝ)| ≤ 1/2

/-- The interior of the same reference cell. -/
def openCell (i : Fin 12) (p : ℝ × ℝ) : Prop :=
  |p.1 - (grid i).1 / (2:ℝ)| < 1/2 ∧ |p.2 - (grid i).2 / (2:ℝ)| < 1/2

/-- A square centered at c with perpendicular half-edges u and (-u₂,u₁).
The two tests are the absolute projections multiplied by the half-side. -/
def closedVar (c u p : ℝ × ℝ) : Prop :=
  |(p.1-c.1)*u.1 + (p.2-c.2)*u.2| ≤ sq u ∧
  |(p.2-c.2)*u.1 - (p.1-c.1)*u.2| ≤ sq u

/-- Interior of the variable square for nonzero u, as ensured by layout. -/
def openVar (c u p : ℝ × ℝ) : Prop :=
  |(p.1-c.1)*u.1 + (p.2-c.2)*u.2| < sq u ∧
  |(p.2-c.2)*u.1 - (p.1-c.1)*u.2| < sq u

/-- Twelve possibly unequal squares of side at least s > 0 in the unit disk
centered at d, with pairwise disjoint interiors. Each squared side is 4 times sq u. -/
def layout (d : ℝ × ℝ) (s : ℝ) (c u : Fin 12 → ℝ × ℝ) : Prop :=
  0 < s ∧ (∀ i, s^2 ≤ 4*sq (u i)) ∧
  (∀ i p, closedVar (c i) (u i) p → sq (p-d) ≤ 1) ∧
  (∀ i j, i ≠ j → ∀ p, openVar (c i) (u i) p → ¬ openVar (c j) (u j) p)

/-- Undo the scaling to a unit disk by multiplying lengths by √5. -/
def enlarge (p : ℝ × ℝ) : ℝ × ℝ := (√5*p.1, √5*p.2)

-- BEGIN HELPERS
private theorem refCell (i : Fin 12) (z : ℝ × ℝ) :
    (Twelve.cross i).closed z ↔ cell i z := by
  simp only [Twelve.Square.closed, Twelve.cross, Twelve.frame, cos_zero, sin_zero,
    mul_zero, mul_one, add_zero, sub_zero]
  rfl

private theorem refOpen (i : Fin 12) (z : ℝ × ℝ) :
    (Twelve.cross i).inside z ↔ openCell i z := by
  simp only [Twelve.Square.inside, Twelve.cross, Twelve.frame, cos_zero, sin_zero,
    mul_zero, mul_one, add_zero, sub_zero]
  rfl
-- END HELPERS

/-- The smallest possible enclosing radius for twelve unit squares is √5. -/
theorem leastRadius (d : ℝ × ℝ) :
    IsLeast {r : ℝ | ∃ c : Fin 12 → ℝ × ℝ, ∃ θ, packs d r c θ} √5 := by
  exact Twelve.least_radius d

/-- At this radius a single rotation and permutation identify all twelve sets,
including their interiors, with the specified array. -/
theorem rigidity {d : ℝ × ℝ} {c : Fin 12 → ℝ × ℝ} {θ : Fin 12 → ℝ}
    (h : packs d √5 c θ) :
    ∃ t : ℝ, ∃ σ : Equiv.Perm (Fin 12), ∀ i z,
      (closedUnit (c i) (θ i) z ↔ cell (σ i) (turn t (z-d))) ∧
      (openUnit (c i) (θ i) z ↔ openCell (σ i) (turn t (z-d))) := by
  obtain ⟨t,σ,H⟩ := Twelve.unique_packing (d := d) (c := c) (θ := θ) h
  exact ⟨t,σ,fun i z => ⟨(H i z).1.trans (refCell _ _), (H i z).2.trans (refOpen _ _)⟩⟩

/-- Exactly twelve is the greatest feasible number at this radius. -/
theorem capacity (d : ℝ × ℝ) :
    IsGreatest {n : ℕ | ∃ c : Fin n → ℝ × ℝ, ∃ θ, packs d √5 c θ} 12 := by
  constructor
  · exact (leastRadius d).1
  rintro n ⟨c,θ,h⟩
  apply Twelve.exact_capacity.2
  refine ⟨fun i => Twelve.relativeSquare d (c i) (θ i), ?_, ?_⟩
  · intro i z hz
    have e := h.2.1 i (z+d)
    change Twelve.worldClosed (c i) (θ i) (z+d) → Twelve.norm2 (z+d-d) ≤ (√5)^2 at e
    rw [Twelve.worldClosed_relative d, add_sub_cancel_right, sq_sqrt (by norm_num)] at e
    exact e hz
  · intro i j hij z hi hj
    have e := h.2.2 i j hij (z+d)
    change Twelve.worldInside (c i) (θ i) (z+d) → ¬Twelve.worldInside (c j) (θ j) (z+d) at e
    rw [Twelve.worldInside_relative d, Twelve.worldInside_relative d, add_sub_cancel_right] at e
    exact e hi hj

/-- In the unit disk, √5/5 = 1/√5 is the greatest achievable minimum side. -/
theorem greatestSide (d : ℝ × ℝ) :
    IsGreatest {s : ℝ | ∃ c u, layout d s c u} (√5/5) := by
  exact Twelve.DiskScore.greatest_score d

/-- At the optimum every side has square 1/5. -/
theorem equalSides {d : ℝ × ℝ} {c u : Fin 12 → ℝ × ℝ}
    (h : layout d (√5/5) c u) (i : Fin 12) : 4 * sq (u i) = 1/5 := by
  exact Twelve.DiskScore.equal_at_optimum (d := d) (c := c) (u := u) h i

/-- Every optimal variable-size layout is the same scaled array. -/
theorem scaledRigidity {d : ℝ × ℝ} {c u : Fin 12 → ℝ × ℝ}
    (h : layout d (√5/5) c u) :
    ∃ t : ℝ, ∃ σ : Equiv.Perm (Fin 12), ∀ i z,
      (closedVar (c i) (u i) z ↔ cell (σ i) (turn t (enlarge (z-d)))) ∧
      (openVar (c i) (u i) z ↔ openCell (σ i) (turn t (enlarge (z-d)))) := by
  obtain ⟨t,σ,H⟩ := Twelve.DiskScore.unique_at_optimum (d := d) (c := c) (u := u) h
  exact ⟨t,σ,fun i z => ⟨(H i z).1.trans (refCell _ _), (H i z).2.trans (refOpen _ _)⟩⟩

end DiskSquares
end

