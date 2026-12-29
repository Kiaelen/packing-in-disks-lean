module
public import PressureTile
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
@[expose] public section

/-! ## Rational lower tangents to the phase penalty -/
namespace ElevenPilot.Pressure
open Real Twelve StarterPanel
set_option maxHeartbeats 2000000

def tangentAt (s b t : ℤ) (k : ℕ) : Bool :=
  let z := (b-k)*100000000+s*t
  let d := if z < 0 then z*1704423097*(turnCos k-10)
                     else z*1704423098*(turnCos k+10)
  decide (221386685*((turnSin k+10)*10^22+d) ≤ (100000000+t)*10^32)

def tangent (s b l w : ℤ) (k : ℕ) : Bool :=
  decide (k < 92160) && tangentAt s b l k && tangentAt s b (-w) k

noncomputable section

theorem tangent_sin {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ π) (hv : 0 ≤ v)
    (hv' : v ≤ π) : sin v ≤ sin u+(v-u)*cos u := by
  rcases lt_trichotomy u v with h|h|h
  · obtain ⟨x,⟨a,b⟩,e⟩ := exists_hasDerivAt_eq_slope sin cos h continuous_sin.continuousOn
      (fun x _ => hasDerivAt_sin x)
    rw [eq_div_iff (sub_pos.mpr h).ne'] at e
    have hc := cos_le_cos_of_nonneg_of_le_pi hu (b.le.trans hv') a.le
    linarith only [e,mul_le_mul_of_nonneg_right hc (sub_pos.mpr h).le]
  · rw [h,sub_self,zero_mul,add_zero]
  · obtain ⟨x,⟨a,b⟩,e⟩ := exists_hasDerivAt_eq_slope sin cos h continuous_sin.continuousOn
      (fun x _ => hasDerivAt_sin x)
    rw [eq_div_iff (sub_pos.mpr h).ne'] at e
    have hc := cos_le_cos_of_nonneg_of_le_pi (hv.trans a.le) hu' b.le
    linarith only [e,mul_le_mul_of_nonneg_right hc (sub_pos.mpr h).le]

private theorem turn_lo : 1704423097 ≤ turnUnit*10^14 := by
  unfold turnUnit; linarith only [pi_gt_d20]
private theorem turn_hi : turnUnit*10^14 ≤ 1704423098 := by
  unfold turnUnit; linarith only [pi_lt_d20]

private theorem adjust {k : ℕ} (hk : k < 92160) (z : ℤ) :
    (z:ℝ)*(turnUnit*10^14)*(10^10*cos (k*turnUnit)) ≤
    ((if z < 0 then z*1704423097*(turnCos k-10) else z*1704423098*(turnCos k+10) : ℤ) : ℝ) := by
  have hk' : (k:ℝ)*turnUnit < π/2 := by
    have hh := mul_lt_mul_of_pos_right (Nat.cast_lt (α:=ℝ) |>.mpr hk) turnUnit_pos
    unfold turnUnit at *; push_cast at hh; linarith only [hh]
  have hc := cos_pos_of_mem_Ioo (show (k:ℝ)*turnUnit ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith only [pi_pos,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) turnUnit_pos.le],hk'⟩)
  have hh := abs_le.mp (turnCos_ok (show k ≤ 184320 by omega))
  split
  · next h =>
      push_cast
      rw [mul_assoc (z:ℝ),mul_assoc (z:ℝ) 1704423097]
      apply mul_le_mul_of_nonpos_left _ ((Int.cast_lt_zero (R:=ℝ)).mpr h).le
      linarith only [mul_le_mul_of_nonneg_right turn_lo (show 0 ≤ 10^10*cos (k*turnUnit) by positivity),hh.2]
  · next h =>
      push_cast
      rw [mul_assoc (z:ℝ),mul_assoc (z:ℝ) 1704423098]
      apply mul_le_mul_of_nonneg_left _ (Int.cast_nonneg (not_lt.mp h))
      linarith only [mul_le_mul_of_nonneg_right turn_hi (show 0 ≤ 10^10*cos (k*turnUnit) by positivity),hh.1]

private theorem at_sound {s b t : ℤ} {k : ℕ}
    (hk : k < 92160) (hc : tangentAt s b t k = true) :
    R*(sin (k*turnUnit)+(tick b+tick s*level t-k*turnUnit)*cos (k*turnUnit)) ≤ level t+1 := by
  let z := (b-k)*100000000+s*t
  let d := if z < 0 then z*1704423097*(turnCos k-10) else z*1704423098*(turnCos k+10)
  have h : (221386685:ℝ)*(((turnSin k:ℝ)+10)*10^22+d) ≤ (100000000+(t:ℝ))*10^32 := by
    exact_mod_cast of_decide_eq_true hc
  have hb : (z:ℝ)*(turnUnit*10^14)*(10^10*cos (k*turnUnit)) ≤ d := adjust hk z
  have hz : (z:ℝ) = ((b:ℝ)-k)*100000000+s*t := by unfold z; push_cast; rfl
  rw [hz] at hb
  unfold R tick level
  linarith only [h,hb,(abs_le.mp (turnSin_ok (show k ≤ 184320 by omega))).1]

theorem tangent_sound {s b l w : ℤ} {k : ℕ} {x : ℝ}
    (hc : tangent s b l w k = true)
    (hl : level l ≤ x) (hw : level w ≤ -x)
    (hx : -1/2 < x) (hu : x ≤ 1157/1000) : tick b + tick s*x ≤ phase R x := by
  simp only [tangent,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hk,h1⟩,h2⟩ := hc
  have h₁ := at_sound hk h1
  have h₂ := at_sound hk h2
  have hn : level (-w) = -level w := by unfold level; rw [Int.cast_neg,neg_div]
  rw [hn] at h₂
  have h₃ : R*(sin (k*turnUnit)+(tick b+tick s*x-k*turnUnit)*cos (k*turnUnit)) ≤ x+1 := by
    rcases le_total 1 (R*tick s*cos (k*turnUnit)) with h|h
    · linarith only [h₂,mul_le_mul_of_nonneg_left (show x ≤ -level w by linarith only [hw]) (sub_nonneg.mpr h)]
    · linarith only [h₁,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h)]
  have hp : 0 < R := by norm_num [R]
  have h₄ : 0 ≤ (x+1)/R := div_nonneg (by linarith only [hx]) hp.le
  have h₅ : (x+1)/R ≤ 1 := by rw [div_le_one hp]; unfold R; linarith only [hu]
  have h₆ : sin (phase R x)=(x+1)/R := sin_arcsin (by linarith only [h₄]) h₅
  have hk' : (k:ℝ)*turnUnit < π/2 := by
    have h := mul_lt_mul_of_pos_right (Nat.cast_lt (α:=ℝ) |>.mpr hk) turnUnit_pos
    unfold turnUnit at *; push_cast at h; linarith only [h]
  have hpos := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) turnUnit_pos.le
  have h₇ := tangent_sin hpos (by linarith only [hk',pi_pos])
    (show 0 ≤ phase R x from arcsin_nonneg.mpr h₄)
    (by unfold phase; linarith only [arcsin_le_pi_div_two ((x+1)/R),pi_pos])
  have h₈ := cos_pos_of_mem_Ioo (show (k:ℝ)*turnUnit ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith only [hpos,pi_pos],hk'⟩)
  rw [h₆] at h₇
  by_contra! he
  linarith only [h₇,(le_div_iff₀' hp).mpr h₃,mul_lt_mul_of_pos_right he h₈]

end
end ElevenPilot.Pressure
