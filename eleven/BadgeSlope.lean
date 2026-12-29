module
public import BadgeAxis
@[expose] public section

/-! ## Lower bounds on the displacement of a separating face -/
namespace ElevenPilot.Badge
open Real Twelve Pressure
noncomputable section
set_option maxHeartbeats 1500000

variable {X Y A B e : ℝ}

theorem Axial.nonnegative (h : Axial X Y A B e) (he : 0 ≤ e) :
    -(1/5)*e ≤ X+B-1 := by
  have hu : e ≤ 2/5 := by linarith only [h.ge,pi_lt_d20]
  have hs := sin_nonneg_of_nonneg_of_le_pi he (by linarith only [h.ge,pi_pos])
  have hc := sub_nonneg.mpr (cos_le_one e)
  have hd : 1-cos e ≤ e/5 := by
    linarith only [one_sub_sq_div_two_le_cos (x:=e),mul_le_mul_of_nonneg_right hu he]
  have ht := h.sat
  rw [abs_of_nonneg hs] at ht
  rcases ht with ht|ht
  · linarith only [ht,hd,he,sin_le he,mul_le_mul_of_nonneg_right h.b hc,
      mul_le_mul_of_nonneg_right h.amax hs]
  · linarith only [ht,hd,he,hs,mul_le_mul_of_nonneg_right h.x hc,
      mul_le_mul_of_nonneg_right h.hi' hs]

theorem Axial.decrease (h : Axial X Y A B e) (he : e ≤ 0) :
    63/100*(-e) ≤ X+B-1 ∨
    (Y+1/2)*sin (-e)-(X-1/2)*cos (-e) ≤ B-1/2 := by
  have hn : 0 ≤ -e := by linarith only [he]
  have hu : -e ≤ 4/5 := by linarith only [h.le,pi_lt_d20]
  have hs := sin_nonneg_of_nonneg_of_le_pi hn (by linarith only [h.le,pi_pos])
  have hc := sub_nonneg.mpr (cos_le_one (-e))
  have hd : 1-cos (-e) ≤ 2/5*(-e) := by
    linarith only [one_sub_sq_div_two_le_cos (x:=-e),mul_le_mul_of_nonneg_right hu hn]
  have hv : 89/100*(-e) ≤ sin (-e) := by
    linarith only [sin_ge_sub_cube hn,hn,mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hn hu 2) hn]
  have ht := h.sat
  rw [←neg_neg e] at ht
  rw [cos_neg,sin_neg,abs_neg,abs_of_nonneg hs] at ht
  rcases ht with ht|ht
  · left
    linarith only [ht,hd,hn,hv,mul_le_mul_of_nonneg_right h.b hc,
      mul_le_mul_of_nonneg_right h.a hs]
  · right
    linarith only [ht]

theorem Axial.stable (h : Axial X Y A B e)
    (hs : 3/4 ≤ X+Y) (hy : 9/100 ≤ Y) :
    0 ≤ e+rate*(X+B-1) := by
  rcases le_total 0 e with he|he
  · linarith only [mul_le_mul_of_nonneg_left (h.nonnegative he) rate_pos.le,
      mul_le_mul_of_nonneg_right rate_bounds.2 he,he]
  have hn : 0 ≤ -e := by linarith only [he]
  have hu : -e ≤ π/4 := by linarith only [h.le]
  have hd : 586/1000*(-e) ≤ X+B-1 := by
    rcases h.decrease he with ht|ht
    · linarith only [ht,hn]
    have hc := cos_nonneg_of_mem_Icc (show -e ∈ Set.Icc (-(π/2)) (π/2) from
      ⟨by linarith only [hn,pi_pos],by linarith only [hu,pi_pos]⟩)
    have hm := sin_nonneg_of_nonneg_of_le_pi hn (by linarith only [hu,pi_pos])
    have tr := tax_min (-e)
    rw [abs_of_nonneg hm,abs_of_nonneg hc] at tr
    have h₂ : 47/100*(-e)^2 ≤ 1-cos (-e) := by
      have k : -e/2 ≤ 4/10 := by linarith only [hu,pi_lt_d20]
      have h₀ : 0 ≤ -e/2 := by linarith only [hn]
      have h₁ : 485/1000*(-e) ≤ sin (-e/2) := by
        linarith only [sin_ge_sub_cube h₀,hn,mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ h₀ k 2) h₀]
      have h₃ := sin_sq_eq_half_sub (-e/2)
      rw [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)] at h₃
      linarith only [h₃,sq_nonneg e,pow_le_pow_left₀
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 485/1000) hn) h₁ 2]
    have h₄ : -e ≤ 786/1000 := by linarith only [hu,pi_lt_d20]
    have h₅ : 0 ≤ sin (-e)-(1-cos (-e)) := by linarith only [tr]
    linarith only [sin_ge_sub_cube hn,hn,h₂,ht,mul_le_mul_of_nonneg_right h₄ (sq_nonneg e),
      mul_le_mul_of_nonneg_right h₄ hn,mul_le_mul_of_nonneg_right hs
        (sub_nonneg.mpr (cos_le_one (-e))),mul_le_mul_of_nonneg_right hy h₅]
  linarith only [mul_le_mul_of_nonneg_left hd rate_pos.le,
    mul_le_mul_of_nonneg_right rate_bounds.1 hn,hn]

end
end ElevenPilot.Badge
