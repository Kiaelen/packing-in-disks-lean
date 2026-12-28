module

public import GridBounds

@[expose] public section

/-!
Integer realization of the grid bound. For positive m, the mesh has
denominator 2m. Thus m = 2^k represents level k+1 in the accompanying note.
The definition of Admits involves genuine real frames and disjointness.
-/
namespace SquareGrid
noncomputable section
open Real

def denom (m : ℕ) : ℝ := 2 * (m:ℝ)
def mesh (m : ℕ) : ℝ := 1 / denom m
def cost (m : ℕ) (g : Cell) : ℕ := (g.x+m)^2 + (g.y+m)^2

def Admits (n m w : ℕ) : Prop :=
  ∃ g : Fin n → Cell,
    (∀ i, valid (core (mesh m) (g i))) ∧
    (∀ i j, i ≠ j →
      apart (core (mesh m) (g i)) (core (mesh m) (g j)) (1-mesh m)) ∧
    ∀ i, cost m (g i) ≤ w

lemma denom_gt {m : ℕ} (hm : 0 < m) : 1 < denom m := by
  have h : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m from hm)
  unfold denom
  linarith

lemma denom_pos {m : ℕ} (hm : 0 < m) : 0 < denom m :=
  zero_lt_one.trans (denom_gt hm)

lemma mesh_pos {m : ℕ} (hm : 0 < m) : 0 < mesh m := one_div_pos.mpr (denom_pos hm)

lemma mesh_lt {m : ℕ} (hm : 0 < m) : mesh m < 1 := by
  apply (div_lt_iff₀ (denom_pos hm)).mpr
  simpa using denom_gt hm

lemma corner_cost {m : ℕ} (hm : 0 < m) (g : Cell) :
    ((core (mesh m) g).a+(1-mesh m)/2)^2 +
    ((core (mesh m) g).b+(1-mesh m)/2)^2 = (cost m g : ℝ)/(denom m)^2 := by
  have h : (0:ℝ) < m := by exact_mod_cast hm
  simp only [core,mid,mesh,denom,cost,Nat.cast_add,Nat.cast_pow]
  field_simp
  ring

theorem to_integer {n m : ℕ} {r : ℝ} (hm : 0 < m) (g : GridFeasible n (mesh m) r) :
    Admits n m ⌊(denom m*r)^2⌋₊ := by
  obtain ⟨f,hf⟩ := g
  refine ⟨f,hf.2.1,hf.2.2.2,?_⟩
  intro i
  have h := upper_corner (hf.2.1 i) (sub_nonneg.mpr (mesh_lt hm).le) (hf.2.2.1 i)
  rw [corner_cost hm] at h
  apply Nat.le_floor
  rw [mul_pow, mul_comm]
  exact (div_le_iff₀ (sq_pos_of_pos (denom_pos hm))).mp h

theorem from_integer {n m w : ℕ} (hm : 0 < m) (g : Admits n m w) :
    GridFeasible n (mesh m) (√(w:ℝ)/denom m) := by
  obtain ⟨f,hv,ha,hc⟩ := g
  refine ⟨f, div_nonneg (Real.sqrt_nonneg _) (denom_pos hm).le, hv, ?_, ha⟩
  intro i
  have hh := mesh_pos hm
  have hx : 0 ≤ (core (mesh m) (f i)).a := by simp only [core,mid]; positivity
  have hy : 0 ≤ (core (mesh m) (f i)).b := by simp only [core,mid]; positivity
  apply contains_all (hv i)
  rw [abs_of_nonneg hx,abs_of_nonneg hy,corner_cost hm,div_pow,
    Real.sq_sqrt (Nat.cast_nonneg w)]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hc i)) (sq_nonneg _)

theorem integer_exists (n : ℕ) {m : ℕ} (hm : 0 < m) : ∃ w, Admits n m w :=
  ⟨_,to_integer hm (unit_to_grid (mesh_pos hm) (unit_nonempty n))⟩

/-- Least integer radial threshold, independent of any search program. -/
def W (n m : ℕ) (hm : 0 < m) : ℕ := by
  classical
  exact Nat.find (integer_exists n hm)

theorem W_admits (n : ℕ) {m : ℕ} (hm : 0 < m) : Admits n m (W n m hm) := by
  classical
  exact Nat.find_spec (integer_exists n hm)

theorem W_min {n m w : ℕ} (hm : 0 < m) (h : Admits n m w) : W n m hm ≤ w := by
  classical
  exact Nat.find_min' (integer_exists n hm) h

theorem grid_attained (n : ℕ) {m : ℕ} (hm : 0 < m) :
    GridFeasible n (mesh m) (√(W n m hm:ℝ)/denom m) :=
  from_integer hm (W_admits n hm)

theorem integer_lower (n : ℕ) {m : ℕ} (hm : 0 < m) :
    lower n (mesh m) = √(W n m hm:ℝ)/denom m := by
  refine le_antisymm (lower_le (grid_attained n hm)) ?_
  apply le_csInf (show {r | GridFeasible n (mesh m) r}.Nonempty from
    ⟨_,grid_attained n hm⟩)
  intro r hr
  have h : GridFeasible n (mesh m) r := hr
  have hu := W_min hm (to_integer hm h)
  have hq : (W n m hm:ℝ) ≤ (denom m*r)^2 :=
    (Nat.cast_le.mpr hu).trans (Nat.floor_le (sq_nonneg _))
  apply (div_le_iff₀ (denom_pos hm)).mpr
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg h.choose_spec.1 (denom_pos hm).le)).mp
  rw [Real.sq_sqrt (Nat.cast_nonneg _),mul_comm r]
  exact hq

theorem integer_sandwich (n : ℕ) {m : ℕ} (hm : 0 < m) :
    √(W n m hm:ℝ)/denom m ≤ radius n ∧
    radius n ≤ √(W n m hm:ℝ)/(denom m-1) ∧
    UnitFeasible n (√(W n m hm:ℝ)/(denom m-1)) := by
  have hl := (grid_bounds n (mesh_pos hm) (mesh_lt hm)).1
  rw [integer_lower n hm] at hl
  have hu := grid_to_unit (mesh_lt hm) (grid_attained n hm)
  have eq : √(W n m hm:ℝ)/denom m/(1-mesh m) =
      √(W n m hm:ℝ)/(denom m-1) := by
    have d := denom_pos hm
    have e := sub_pos.mpr (denom_gt hm)
    have s := sub_pos.mpr (mesh_lt hm)
    unfold mesh at s ⊢
    field_simp
  rw [eq] at hu
  exact ⟨hl,radius_le hu,hu⟩

theorem monotone_grid (n : ℕ) {m : ℕ} (hm : 0 < m) :
    √(W n m hm:ℝ)/denom m ≤ √(W n (2*m) (by omega):ℝ)/denom (2*m) := by
  rw [← integer_lower n hm,← integer_lower n (show 0 < 2*m by omega)]
  have he : mesh (2*m) = mesh m / 2 := by
    unfold mesh denom
    rw [Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [he]
  exact nested_lower n (mesh_pos hm)

end
end SquareGrid
