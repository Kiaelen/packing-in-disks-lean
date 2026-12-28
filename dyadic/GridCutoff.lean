module

public import IntegerGrid

@[expose] public section

/-!
The rectangular cutoff bounds every optimal grid label. This finite
coordinate reduction leaves the real unit directions unrestricted.
-/
namespace SquareGrid
noncomputable section
open Real

private def offset (i a : ℕ) : ℝ := (i:ℝ)+1/2-(a:ℝ)/2

private lemma edge_bound {i a : ℕ} (hi : i < a) :
    |offset i a|+1/2 ≤ (a:ℝ)/2 := by
  have hu : (i:ℝ)+1 ≤ (a:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hi)
  have hl : (0:ℝ) ≤ i := Nat.cast_nonneg _
  unfold offset
  rw [← le_sub_iff_add_le,abs_le]
  constructor <;> linarith

private lemma same_index {i j a : ℕ} {x : ℝ}
    (hi : |x-offset i a| < 1/2) (hj : |x-offset j a| < 1/2) : i = j := by
  simp only [abs_lt,offset] at hi hj
  rcases lt_trichotomy i j with h|h|h
  · have b : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt h)
    linarith
  · exact h
  · have b : (j:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt h)
    linarith

theorem rectangle {n a b : ℕ} (ha : 0 < a) (hn : n ≤ a*b) :
    UnitFeasible n (√((a:ℝ)^2+(b:ℝ)^2)/2) := by
  let f : Fin n → Pose := fun i => ⟨1,0,offset (i.val%a) a,offset (i.val/a) b⟩
  have hv (i) : valid (f i) := by norm_num [valid,f]
  refine ⟨f,by positivity,hv,?_,?_⟩
  · intro i
    apply contains_all (hv i)
    have ex := edge_bound (Nat.mod_lt i.val ha)
    have hy : i.val/a < b := (Nat.div_lt_iff_lt_mul ha).mpr
      (i.isLt.trans_le (by rwa [Nat.mul_comm]))
    have ey := edge_bound hy
    simp only [f,div_pow,Real.sq_sqrt (show 0 ≤ (a:ℝ)^2+(b:ℝ)^2 by positivity)]
    have hx2 := pow_le_pow_left₀ (by positivity) ex 2
    have hy2 := pow_le_pow_left₀ (by positivity) ey 2
    linarith
  · intro i j h z hi hj
    simp only [inside,X,Y,f,one_mul,zero_mul,add_zero,sub_zero] at hi hj
    have ex := same_index hi.1 hj.1
    have ey := same_index hi.2 hj.2
    apply h
    apply Fin.ext
    calc
      _ = i.val%a+a*(i.val/a) := (Nat.mod_add_div i.val a).symm
      _ = j.val%a+a*(j.val/a) := by rw [ex,ey]
      _ = _ := Nat.mod_add_div _ _

theorem rectangular_cutoff {n a b m : ℕ} (hm : 0 < m) (ha : 0 < a) (hn : n ≤ a*b) :
    W n m hm ≤ m^2*(a^2+b^2) := by
  have h := W_min hm (to_integer hm (unit_to_grid (mesh_pos hm) (rectangle ha hn)))
  have e : (denom m*(√((a:ℝ)^2+(b:ℝ)^2)/2))^2 = ((m^2*(a^2+b^2) : ℕ):ℝ) := by
    rw [mul_pow,div_pow,Real.sq_sqrt (by positivity)]
    unfold denom
    push_cast
    ring
  rw [e,Nat.floor_natCast] at h
  exact h

theorem bounded_labels {n a b m : ℕ} (hm : 0 < m) (ha : 0 < a) (hn : n ≤ a*b)
    (g : Cell) (hg : cost m g ≤ W n m hm) :
    g.x+m ≤ m*(a+b) ∧ g.y+m ≤ m*(a+b) := by
  have h := hg.trans (rectangular_cutoff hm ha hn)
  have h1 : m^2*(a^2+b^2) ≤ (m*(a+b))^2 := by
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  have h2 := h.trans h1
  unfold cost at h2
  constructor
  · exact (sq_le_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp
      ((Nat.le_add_right _ _).trans h2)
  · exact (sq_le_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp
      ((Nat.le_add_left _ _).trans h2)

/-- A uniform absolute error bound for the lower endpoint. -/
theorem gap_control (n : ℕ) {h : ℝ} (hp : 0 < h) (hs : h < 1) :
    0 ≤ radius n - lower n h ∧ radius n - lower n h ≤ h*((n:ℝ)+1) := by
  obtain ⟨hl,hu⟩ := grid_bounds n hp hs
  have hu' := (le_div_iff₀ (sub_pos.mpr hs)).mp hu
  have hr := radius_le (unit_nonempty n)
  exact ⟨sub_nonneg.mpr hl,by linarith [mul_le_mul_of_nonneg_left hr hp.le]⟩

theorem all_dyadic_levels (n k : ℕ) :
    ∃ w : ℕ, Admits n (2^k) w ∧ (∀ w', Admits n (2^k) w' → w ≤ w') ∧
    √(w:ℝ)/(2:ℝ)^(k+1) ≤ radius n ∧
    radius n ≤ √(w:ℝ)/((2:ℝ)^(k+1)-1) ∧
    UnitFeasible n (√(w:ℝ)/((2:ℝ)^(k+1)-1)) := by
  have hk : 0 < (2:ℕ)^k := by positivity
  refine ⟨_,W_admits n hk, fun _ h => W_min hk h, ?_⟩
  have h := integer_sandwich n hk
  have eq : denom (2^k) = (2:ℝ)^(k+1) := by
    unfold denom
    push_cast
    rw [pow_succ,mul_comm]
  rwa [eq] at h

end
end SquareGrid
