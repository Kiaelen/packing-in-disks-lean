module

public import Corners

@[expose] public section

namespace Twelve.TenClass
open Real Rigid TenMeasure
noncomputable section
set_option maxHeartbeats 900000

def Arm (x : ℝ) := 1/2 ≤ |x| ∧ |x| ≤ 3/2

def OutsideCorners (q : Square) : Prop :=
  ∀ x y : ℝ, Arm x → Arm y → ¬ q.inside (x,y)

lemma corner_sign (x : ℝ) (h : Arm x) :
    ∃ a : ℝ, |a| = 1 ∧ |x-a| ≤ 1/2 := by
  unfold Arm at h
  rcases le_total 0 x with p|p
  · rw [abs_of_nonneg p] at h
    exact ⟨1,abs_one,abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · rw [abs_of_nonpos p] at h
    exact ⟨-1,by norm_num,abs_le.mpr ⟨by linarith, by linarith⟩⟩

def Corners {n : ℕ} (Q : Fin n → Square) (U : Finset (Fin n)) :=
  ∀ x y : ℝ, |x|=1 → |y|=1 → ∃ i ∈ U, center (Q i) = (x,y) ∧ aligned (Q i)

theorem emptyCorners {n : ℕ} {Q : Fin n → Square} {s : ℝ} {U : Finset (Fin n)}
    (P : Packing Q s) (C : Corners Q U) {j : Fin n} (hj : j ∉ U) :
    OutsideCorners (Q j) := by
  intro x y hx hy
  obtain ⟨a,ha,dx⟩ := corner_sign x hx
  obtain ⟨b,hb,dy⟩ := corner_sign y hy
  obtain ⟨i,hi,he,al⟩ := C _ _ ha hb
  apply avoid P (show i ≠ j from fun eq => hj (eq ▸ hi))
  rw [aligned_closed al,he]
  exact ⟨dx,dy⟩

lemma center_small {q : Square} (h : Inner q) :
    |(center q).1| < 1 ∧ |(center q).2| < 1 := by
  have h1 : norm2 (center q) < 1 := by rw [norm_center]; exact h
  unfold norm2 at h1
  exact ⟨abs_lt_of_sq_lt_sq (by linarith [sq_nonneg (center q).2]) (by norm_num),
    abs_lt_of_sq_lt_sq (by linarith [sq_nonneg (center q).1]) (by norm_num)⟩

lemma offset (x : ℝ) (h : 3/10 ≤ |x|) (l : |x| < 1) :
    ∃ d : ℝ, |d| = 1/5 ∧ Arm (x+d) := by
  rcases le_total 0 x with p|p
  · rw [abs_of_nonneg p] at h l
    refine ⟨1/5, by norm_num, ?_⟩
    unfold Arm
    rw [abs_of_nonneg (by linarith : 0 ≤ x+1/5)]
    constructor <;> linarith
  · rw [abs_of_nonpos p] at h l
    refine ⟨-(1/5),by norm_num,?_⟩
    unfold Arm
    rw [abs_of_nonpos (by linarith : x+-(1/5) ≤ 0)]
    constructor <;> linarith

lemma local_inside (q : Square) (d e : ℝ) :
    q.inside ((center q).1+d,(center q).2+e) ↔
    |d*cos q.θ+e*sin q.θ| < 1/2 ∧ |e*cos q.θ-d*sin q.θ| < 1/2 := by
  have a := congrArg Prod.fst (local_center q)
  have b := congrArg Prod.snd (local_center q)
  simp only [frame] at a b
  simp only [Square.inside,frame]
  rw [show ((center q).1+d)*cos q.θ+((center q).2+e)*sin q.θ-q.a =
          d*cos q.θ+e*sin q.θ by linarith,
      show ((center q).2+e)*cos q.θ-((center q).1+d)*sin q.θ-q.b =
          e*cos q.θ-d*sin q.θ by linarith]

private lemma strict_axes (q : Square) (h : ¬aligned q) :
    |cos q.θ| < 1 ∧ |sin q.θ| < 1 := by
  have a : sin q.θ ≠ 0 := fun e => h (Or.inl e)
  have b : cos q.θ ≠ 0 := fun e => h (Or.inr e)
  have e := sin_sq_add_cos_sq q.θ
  exact ⟨abs_lt_of_sq_lt_sq (by linarith [sq_pos_of_ne_zero a]) (by norm_num),
    abs_lt_of_sq_lt_sq (by linarith [sq_pos_of_ne_zero b]) (by norm_num)⟩

private lemma slice (y d c s : ℝ) (hd : |d| = 1/5) (hy : |y| < 1)
    (hc : |c| < 1) (hs : |s| < 1) (eq : c^2+s^2=1)
    (no : ∀ e : ℝ, Arm (y+e) → ¬ (|d*c+e*s| < 1/2 ∧ |e*c-d*s| < 1/2)) : False := by
  have small : |y| < 1/2 := by
    by_contra! h
    apply no 0 (by rw [add_zero]; exact ⟨h,by linarith⟩)
    simp only [zero_mul, add_zero, zero_sub, abs_neg, abs_mul,hd]
    constructor <;> linarith
  apply chord c s d (1/2-y) (1/2+y) hc hs eq hd
    (by linarith [(abs_lt.mp small).2]) (by linarith [(abs_lt.mp small).1]) (by ring)
  · exact no _ (by rw [add_sub_cancel]; norm_num [Arm])
  · exact no _ (by rw [show y + -(1/2+y) = -(1/2) by ring]; norm_num [Arm])

/-- A tilted square in the remaining cross has both coordinates strictly
smaller than 3/10 in absolute value. -/
theorem tilt {q : Square} (h : Inner q) (a : ¬aligned q) (no : OutsideCorners q) :
    |(center q).1| < 3/10 ∧ |(center q).2| < 3/10 := by
  obtain ⟨hc,hs⟩ := strict_axes q a
  obtain ⟨hx,hy⟩ := center_small h
  constructor
  · by_contra! hh
    obtain ⟨d,hd,ha⟩ := offset _ hh hx
    apply slice _ d _ _ hd hy hc hs (cos_sq_add_sin_sq q.θ)
    intro e he
    rw [← local_inside]
    exact no _ _ ha he
  · by_contra! hh
    obtain ⟨d,hd,ha⟩ := offset _ hh hy
    apply slice _ d _ _ hd hx hs hc (sin_sq_add_cos_sq q.θ)
    intro e he
    have hb := no _ _ he ha
    rw [local_inside] at hb
    rw [add_comm,abs_sub_comm]
    exact hb

/-- In the aligned case the center lies on an axis. -/
theorem axis {q : Square} (h : Inner q) (a : aligned q) (no : OutsideCorners q) :
    (center q).1 = 0 ∨ (center q).2 = 0 := by
  have edge (x : ℝ) (hx : x ≠ 0) (le : |x| < 1) :
      ∃ z, Arm z ∧ |z-x| < 1/2 := by
    rcases lt_or_gt_of_ne hx with h|h
    · rw [abs_of_neg h] at le
      exact ⟨-(1/2), by norm_num [Arm], abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    · rw [abs_of_pos h] at le
      exact ⟨1/2, by norm_num [Arm],abs_lt.mpr ⟨by linarith,by linarith⟩⟩
  by_contra! hh
  obtain ⟨x,hx,dx⟩ := edge _ hh.1 (center_small h).1
  obtain ⟨y,hy,dy⟩ := edge _ hh.2 (center_small h).2
  exact no x y hx hy ((aligned_inside a _).mpr ⟨dx,dy⟩)

end
end Twelve.TenClass
