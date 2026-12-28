module

public import SquareGrid

@[expose] public section

/-!
Upscaling, infimum bounds, and monotonicity. No attainment of the
continuous optimum is assumed.
-/
namespace SquareGrid
noncomputable section
open Real

def enlarge (p : Pose) (s : ℝ) : Pose := ⟨p.u,p.v,p.a/s,p.b/s⟩

private def shrink (s : ℝ) (z : Point) : Point := (s*z.1,s*z.2)

private lemma scaled_coord (x a : ℝ) {s : ℝ} (hs : 0 < s) :
    |s*x-a| = s*|x-a/s| := by
  have e : s*x-a = s*(x-a/s) := by field_simp
  rw [e,abs_mul,abs_of_pos hs]

private lemma scaled_X (p : Pose) (s : ℝ) (z : Point) :
    X p (shrink s z) = s*X p z := by simp only [X,shrink]; ring

private lemma scaled_Y (p : Pose) (s : ℝ) (z : Point) :
    Y p (shrink s z) = s*Y p z := by simp only [Y,shrink]; ring

private lemma enlarged_closed (p : Pose) {s : ℝ} (hs : 0 < s) (z : Point)
    (h : closed (enlarge p s) 1 z) : closed p s (shrink s z) := by
  change |X p z-p.a/s| ≤ 1/2 ∧ |Y p z-p.b/s| ≤ 1/2 at h
  unfold closed
  rw [scaled_X,scaled_Y,scaled_coord _ _ hs,scaled_coord _ _ hs]
  constructor <;> linarith [mul_le_mul_of_nonneg_left h.1 hs.le,
    mul_le_mul_of_nonneg_left h.2 hs.le]

private lemma enlarged_inside (p : Pose) {s : ℝ} (hs : 0 < s) (z : Point)
    (h : inside (enlarge p s) 1 z) : inside p s (shrink s z) := by
  change |X p z-p.a/s| < 1/2 ∧ |Y p z-p.b/s| < 1/2 at h
  unfold inside
  rw [scaled_X,scaled_Y,scaled_coord _ _ hs,scaled_coord _ _ hs]
  constructor <;> linarith [mul_lt_mul_of_pos_left h.1 hs,mul_lt_mul_of_pos_left h.2 hs]

theorem enlarge_packing {n : ℕ} {f : Fin n → Pose} {s r : ℝ}
    (hs : 0 < s) (hp : Packing f s r) : Packing (fun i => enlarge (f i) s) 1 (r/s) := by
  refine ⟨div_nonneg hp.1 hs.le, hp.2.1, ?_, ?_⟩
  · intro i z h
    have b := hp.2.2.1 i _ (enlarged_closed (f i) hs z h)
    simp only [shrink] at b
    rw [div_pow]
    apply (le_div_iff₀ (by positivity : 0 < s^2)).mpr
    linarith
  · intro i j hij z hi hj
    exact hp.2.2.2 i j hij _ (enlarged_inside _ hs z hi) (enlarged_inside _ hs z hj)

theorem grid_to_unit {n : ℕ} {h r : ℝ} (hh : h < 1) (g : GridFeasible n h r) :
    UnitFeasible n (r/(1-h)) := by
  obtain ⟨f,hf⟩ := g
  exact ⟨_,enlarge_packing (sub_pos.mpr hh) hf⟩

theorem unit_nonempty (n : ℕ) : UnitFeasible n (n+1) := by
  let f : Fin n → Pose := fun i => ⟨1,0,(i.val:ℝ),0⟩
  have hv (i) : valid (f i) := by norm_num [valid,f]
  refine ⟨f,by positivity,hv,?_,?_⟩
  · intro i
    apply contains_all (hv i)
    have h : (i.val:ℝ) < (n:ℝ) := by exact_mod_cast i.isLt
    have h0 : 0 ≤ (i.val:ℝ) := by positivity
    simp only [f,abs_zero,abs_of_nonneg h0]
    nlinarith [pow_le_pow_left₀ h0 h.le 2]
  · intro i j ne z hi hj
    simp only [inside,X,Y,f,zero_mul,one_mul,add_zero,sub_zero,abs_lt] at hi hj
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun e => ne (Fin.ext e)) with h|h
    · have g : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt h)
      linarith
    · have g : (j.val:ℝ)+1 ≤ (i.val:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt h)
      linarith

theorem radius_le {n : ℕ} {r : ℝ} (h : UnitFeasible n r) : radius n ≤ r :=
  csInf_le (show BddBelow {t | UnitFeasible n t} from
    ⟨0,fun _ h => h.choose_spec.1⟩) h

lemma lower_le {n : ℕ} {h r : ℝ} (g : GridFeasible n h r) : lower n h ≤ r :=
  csInf_le (show BddBelow {t | GridFeasible n h t} from
    ⟨0,fun _ h => h.choose_spec.1⟩) g

theorem radius_nonneg (n : ℕ) : 0 ≤ radius n := by
  apply le_csInf (show {t | UnitFeasible n t}.Nonempty from ⟨_,unit_nonempty n⟩)
  intro r h
  exact h.choose_spec.1

theorem grid_bounds (n : ℕ) {h : ℝ} (hh : 0 < h) (hh' : h < 1) :
    lower n h ≤ radius n ∧ radius n ≤ lower n h / (1-h) := by
  constructor
  · apply le_csInf (show {r | UnitFeasible n r}.Nonempty from ⟨_,unit_nonempty n⟩)
    exact fun _ hr => lower_le (unit_to_grid hh hr)
  · apply (le_div_iff₀ (sub_pos.mpr hh')).mpr
    apply le_csInf (show {r | GridFeasible n h r}.Nonempty from
      ⟨_,unit_to_grid hh (unit_nonempty n)⟩)
    exact fun _ hr => (le_div_iff₀ (sub_pos.mpr hh')).mp (radius_le (grid_to_unit hh' hr))

theorem nested_lower (n : ℕ) {h : ℝ} (hh : 0 < h) :
    lower n h ≤ lower n (h/2) := by
  apply le_csInf (show {r | GridFeasible n (h/2) r}.Nonempty from
    ⟨_,unit_to_grid (by positivity) (unit_nonempty n)⟩)
  exact fun _ hr => lower_le (fine_to_coarse hh.le hr)

end
end SquareGrid
