module

public import ElevenArcData
public import DiskTrig

@[expose] public section

/-!
# Trigonometric bounds for outer squares

Three isolated cosine samples suffice. Their Taylor remainders and the
approximation of π are handled by DiskTrig.check_sound.
-/
namespace ElevenOuter
open Real
noncomputable section

def strongWidth : ℝ := 40730*π/(1024*180)
def sideAngle : ℝ := 37*π/360
def s : ℝ := 6398/10000
def S (a : ℝ) : ℝ := arcsin (a/r)
def C (a : ℝ) : ℝ := r*cos (S a)

theorem r_pos : 0 < r := by norm_num [r]
theorem sideAngle_pos : 0 < sideAngle := by unfold sideAngle; positivity
theorem strong_range : 0 < strongWidth ∧ strongWidth < π/4 := by
  unfold strongWidth
  constructor <;> linarith [pi_pos]

theorem strong_sin : sin strongWidth ≤ s := by
  have h := Twelve.DiskTrig.check_sound 92160 100000000 51430 63977965
    (by decide) (by decide) (by decide) (by decide +kernel)
  rw [← cos_pi_div_two_sub,show π/2 - strongWidth =
    (↑(51430:ℕ):ℝ)*(π/(2*↑(92160:ℕ))) by unfold strongWidth; push_cast; ring]
  unfold s
  push_cast at h
  linarith only [(abs_le.mp h).2]

theorem strong_cos : 3/4 ≤ cos strongWidth := by
  have h := strong_sin
  unfold s at h
  obtain ⟨ha,hb⟩ := strong_range
  have hx := sin_nonneg_of_nonneg_of_le_pi ha.le (by linarith [pi_pos])
  have hy := cos_nonneg_of_mem_Icc (show strongWidth ∈ Set.Icc (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos],by linarith [pi_pos]⟩)
  nlinarith [sin_sq_add_cos_sq strongWidth,pow_le_pow_left₀ hx h 2]

theorem side_cos : 1264/1000 ≤ r*cos sideAngle ∧ r*cos sideAngle ≤ 12642/10000 := by
  have h := Twelve.DiskTrig.check_sound 180 100000000 37 94832366
    (by decide) (by decide) (by decide) (by decide +kernel)
  rw [show sideAngle = (↑(37:ℕ):ℝ)*(π/(2*↑(180:ℕ))) by unfold sideAngle; push_cast; ring]
  unfold r
  push_cast at h
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

theorem side_sin : 0 ≤ r*sin sideAngle ∧ r*sin sideAngle ≤ 423/1000 := by
  have h := Twelve.DiskTrig.check_sound 180 100000000 143 31730466
    (by decide) (by decide) (by decide) (by decide +kernel)
  rw [← cos_pi_div_two_sub,show π/2 - sideAngle =
    (↑(143:ℕ):ℝ)*(π/(2*↑(180:ℕ))) by unfold sideAngle; push_cast; ring]
  unfold r
  push_cast at h
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

theorem S_mono : Monotone S :=
  fun _ _ h => arcsin_le_arcsin (div_le_div_of_nonneg_right h r_pos.le)
theorem S_neg (a : ℝ) : S (-a) = -S a := by rw [S,neg_div,arcsin_neg]; rfl
theorem S_max (a : ℝ) : S a ≤ π/2 := arcsin_le_pi_div_two _
theorem S_nonneg {a : ℝ} (h : 0 ≤ a) : 0 ≤ S a := arcsin_nonneg.mpr (div_nonneg h r_pos.le)
theorem S_saturated {a : ℝ} (h : r ≤ a) : S a = π/2 :=
  arcsin_of_one_le ((one_le_div r_pos).mpr h)
theorem C_nonneg (a : ℝ) : 0 ≤ C a := mul_nonneg r_pos.le (cos_arcsin_nonneg _)

theorem sin_S {a : ℝ} (hl : -r ≤ a) (hu : a ≤ r) : r*sin (S a) = a := by
  have h₁ : -1 ≤ a/r := by rw [le_div_iff₀ r_pos]; linarith
  rw [S,sin_arcsin h₁ ((div_le_one r_pos).mpr hu),mul_div_cancel₀ _ r_pos.ne']

theorem C_sq {a : ℝ} (hl : -r ≤ a) (hu : a ≤ r) : C a ^ 2 = r^2 - a^2 := by
  have h := congrArg (fun t => t^2) (sin_S hl hu)
  unfold C
  linear_combination r^2*sin_sq_add_cos_sq (S a) - h

theorem cos_sum {a b : ℝ} (ha : -r ≤ a) (ha' : a ≤ r) (hb : -r ≤ b) (hb' : b ≤ r) :
    r^2 * cos (S a + S b) = C a * C b - a * b := by
  rw [cos_add]
  unfold C
  linear_combination -(r * sin (S b)) * sin_S ha ha' - a * sin_S hb hb'

theorem perp {a b : ℝ} (ha : -r ≤ a) (ha' : a ≤ r) (hb : -r ≤ b) (hb' : b ≤ r)
    (t : ℝ) : (C a*C b)^2 - (t*r^2+a*b)^2 =
      r^2 * ((1-t^2)*r^2 - (a^2+b^2+2*t*a*b)) := by
  rw [mul_pow (C a),C_sq ha ha',C_sq hb hb']
  ring

/-- A chord with one coordinate projection equal to one. -/
theorem opposite {a b : ℝ} (h : a-b = 1) (ha : a ≤ r) (hb : -r ≤ b) :
    strongWidth ≤ S a - S b := by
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
    (sub_nonneg.mpr (S_mono (by linarith : b ≤ a))) (by linarith [strong_range.2,pi_pos]) hh
  unfold r at h₄
  linarith only [h₄,sq_nonneg (C a-C b),strong_cos,h₅]

end
end ElevenOuter
