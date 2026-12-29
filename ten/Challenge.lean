module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section

/-!
# Ten squares in a disk

For each tile the center is an arbitrary point in the original plane and
the angle is an arbitrary real number. The disk is centered at the origin.
All points of every closed square must lie in the disk. Interiors must be
disjoint. The side lengths can vary independently in the last two theorems.
-/
namespace TenDisk
open Real
noncomputable section

abbrev Pt := ℝ × ℝ

/-- Components in the coordinate frame making angle α with the axes. -/
def rotate (α : ℝ) (z : Pt) : Pt :=
  (z.1*cos α + z.2*sin α, z.2*cos α - z.1*sin α)

def closed (c : Pt) (θ d : ℝ) (z : Pt) : Prop :=
  |(rotate θ (z-c)).1| ≤ d/2 ∧ |(rotate θ (z-c)).2| ≤ d/2

def inside (c : Pt) (θ d : ℝ) (z : Pt) : Prop :=
  |(rotate θ (z-c)).1| < d/2 ∧ |(rotate θ (z-c)).2| < d/2

def Packing {n : ℕ} (c : Fin n → Pt) (θ d : Fin n → ℝ) (R : ℝ) : Prop :=
  0 ≤ R ∧ (∀ i, 0 < d i) ∧
  (∀ i z, closed (c i) (θ i) (d i) z → z.1^2+z.2^2 ≤ R^2) ∧
  ∀ i j, i ≠ j → ∀ z, inside (c i) (θ i) (d i) z → ¬inside (c j) (θ j) (d j) z

def Feasible (n : ℕ) (R : ℝ) : Prop :=
  ∃ c θ, Packing (n:=n) c θ (fun _i => 1) R

/-- Sites of the displayed family before a common scaling and rotation. -/
def sites (a b t u v w : ℝ) : Fin 10 → Pt :=
  ![(-1,1),(0,a),(1,1),(t,0),(u,0),(v,0),(w,0),(-1,-1),(0,-b),(1,-1)]

/-- All frames are parallel up to a quarter turn. The two vertical sites
and the four sites of the middle row vary subject to the displayed bounds. -/
def Family (c : Fin 10 → Pt) (θ : Fin 10 → ℝ) (d : ℝ) : Prop :=
  ∃ α a b t u v w : ℝ, ∃ σ : Equiv.Perm (Fin 10),
    1 ≤ a ∧ a ≤ (√17-1)/2 ∧ 1 ≤ b ∧ b ≤ (√17-1)/2 ∧
    -((√17-1)/2) ≤ t ∧ t+1 ≤ u ∧ u+1 ≤ v ∧ v+1 ≤ w ∧ w ≤ (√17-1)/2 ∧
    ∀ i, rotate α (c (σ i)) =
      (d*(sites a b t u v w i).1,d*(sites a b t u v w i).2) ∧
      (sin (θ (σ i)-α) = 0 ∨ cos (θ (σ i)-α) = 0)

/-- The exact minimum is attained, and no smaller radius is feasible. -/
theorem minimum : IsLeast {R : ℝ | Feasible 10 R} (3/√2) := by
  sorry

/-- Exactly ten unit squares fit at the threshold radius. -/
theorem capacity : IsGreatest {n : ℕ | Feasible n (3/√2)} 10 := by
  sorry

/-- Both directions of the classification, without a contact assumption. -/
theorem classification (c : Fin 10 → Pt) (θ : Fin 10 → ℝ) :
    Packing c θ (fun _i => 1) (3/√2) ↔ Family c θ 1 := by
  sorry

/-- In the unit disk this is the largest possible shortest side,
even when the ten squares may have different side lengths. -/
theorem largest_minimum :
    IsGreatest {s : ℝ | ∃ c θ d, Packing (n:=10) c θ d 1 ∧ s = ⨅ i, d i} (√2/3) := by
  sorry

/-- Equality forces all side lengths and the entire scaled configuration. -/
theorem equality (c : Fin 10 → Pt) (θ d : Fin 10 → ℝ) :
    Packing c θ d 1 ∧ (⨅ i, d i) = √2/3 ↔
      (∀ i, d i = √2/3) ∧ Family c θ (√2/3) := by
  sorry

end
end TenDisk
