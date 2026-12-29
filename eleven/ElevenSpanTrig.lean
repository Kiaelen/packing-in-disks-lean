module

public import ElevenArc

@[expose] public section

/-! ## Constants for two consecutive outer arcs -/
namespace ElevenOuter.Span
open Real
noncomputable section

def cap : ℝ := 173*π/720
def halfSpan : ℝ := 83*π/360
def gapLimit : ℝ := 46*π/180
def R : ℝ := 149/100
def c₁ : ℝ := R*cos halfSpan/r
def s₁ : ℝ := R*sin halfSpan/r
def K : ℝ := 686/1000

theorem cap_range : 0 < cap ∧ cap < π/4 := by unfold cap; constructor <;> linarith [pi_pos]
theorem cap_sin : sin cap ≤ K := by
  have h := Twelve.DiskTrig.check_sound 360 100000000 187 68518299
    (by decide) (by decide) (by decide) (by decide +kernel)
  rw [← cos_pi_div_two_sub,show π/2 - cap =
    (↑(187:ℕ):ℝ)*(π/(2*↑(360:ℕ))) by unfold cap; push_cast; ring]
  unfold K
  push_cast at h
  linarith only [(abs_le.mp h).2]

theorem cap_cos : 72/100 ≤ cos cap := by
  have h := cap_sin
  unfold K at h
  obtain ⟨ha,hb⟩ := cap_range
  have hx := sin_nonneg_of_nonneg_of_le_pi ha.le (by linarith [pi_pos])
  have hy := cos_nonneg_of_mem_Icc (show cap ∈ Set.Icc (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos],by linarith [pi_pos]⟩)
  nlinarith [sin_sq_add_cos_sq cap,pow_le_pow_left₀ hx h 2]

theorem c₁_bounds : 837/1000 ≤ c₁ ∧ c₁ ≤ 838/1000 := by
  have h := Twelve.DiskTrig.check_sound 180 100000000 83 74895572
    (by decide) (by decide) (by decide) (by decide +kernel)
  unfold c₁ R r
  rw [show halfSpan = (↑(83:ℕ):ℝ)*(π/(2*↑(180:ℕ))) by unfold halfSpan; push_cast; ring]
  push_cast at h
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

theorem s₁_bounds : 740/1000 ≤ s₁ ∧ s₁ ≤ 741/1000 := by
  have h := Twelve.DiskTrig.check_sound 180 100000000 97 66262005
    (by decide) (by decide) (by decide) (by decide +kernel)
  unfold s₁ R r
  rw [← cos_pi_div_two_sub,show π/2 - halfSpan =
    (↑(97:ℕ):ℝ)*(π/(2*↑(180:ℕ))) by unfold halfSpan; push_cast; ring]
  push_cast at h
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

theorem gap_cos {δ : ℝ} (hδ : |δ| ≤ gapLimit) :
    694/1000 ≤ cos δ ∧ |sin δ| ≤ 72/100 := by
  have h := Twelve.DiskTrig.check_sound 90 100000000 46 69465837
    (by decide) (by decide) (by decide) (by decide +kernel)
  have hg := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    (by unfold gapLimit; linarith [pi_pos]) hδ
  rw [cos_abs,show gapLimit = (↑(46:ℕ):ℝ)*(π/(2*↑(90:ℕ))) by unfold gapLimit; push_cast; ring] at hg
  push_cast at h
  have hc : 694/1000 ≤ cos δ := by linarith only [hg,(abs_le.mp h).1]
  exact ⟨hc,by nlinarith [sq_abs (sin δ),sin_sq_add_cos_sq δ]⟩

theorem chord {a b : ℝ} (h : a-b = 1) (ha : a ≤ r) (hb : -r ≤ b) :
    cap ≤ S a - S b := by
  have h₁ := C_sq (show -r ≤ a by linarith) ha
  have h₂ := C_sq hb (show b ≤ r by linarith)
  have h₃ : r^2 * cos (S a - S b) = C a * C b + a*b := by
    rw [cos_sub]
    unfold C
    linear_combination (r*sin (S b))*sin_S (by linarith) ha + a*sin_S hb (by linarith)
  have h₄ : (C a-C b)^2 = 2*r^2*(1-cos (S a-S b)) - 1 := by
    linear_combination h₁+h₂+2*h₃-(a-b+1)*h
  by_contra! hh
  have h₅ := cos_lt_cos_of_nonneg_of_le_pi
    (sub_nonneg.mpr (S_mono (by linarith : b ≤ a))) (by linarith [cap_range.2,pi_pos]) hh
  unfold r at h₄
  linarith only [h₄,sq_nonneg (C a-C b),cap_cos,h₅]

end
end ElevenOuter.Span
