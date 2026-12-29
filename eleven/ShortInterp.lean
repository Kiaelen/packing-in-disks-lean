module
public import ChordTrig
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-! ## A linear angular inequality on a whole sector

An upper bound at the two ends includes an explicit curvature allowance.
The proof only needs the absolute sum of the sine and cosine coefficients.
-/
namespace ElevenPilot.Short
open Real Twelve Twelve.Three
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

def unit16 (k : ℤ) : ℤ :=
  k * if k < 0 then 5454153912483 else 5454153912482

theorem unit16_le (k : ℤ) : (unit16 k : ℝ) ≤ 10^16 * degrees k := by
  have e := pi_gt_d20
  have f := pi_lt_d20
  unfold unit16 degrees unit
  split
  · rename_i h
    push_cast
    have hk : (k:ℝ) ≤ 0 := Int.cast_nonpos.mpr h.le
    linarith only [hk,mul_le_mul_of_nonpos_left f.le hk]
  · rename_i h
    push_cast
    have hk : (0:ℝ) ≤ k := Int.cast_nonneg (le_of_not_gt h)
    linarith only [hk,mul_le_mul_of_nonneg_left e.le hk]

private theorem rem_sin {v : ℝ} (hv : |v| ≤ 2) : |sin v-v| ≤ v^2/2 := by
  have aux (x : ℝ) (hl : 0 ≤ x) (hu : x ≤ 2) : |sin x-x| ≤ x^2/2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (sin_le hl))]
    linarith only [sin_ge_sub_cube hl,sq_nonneg x,
      mul_le_mul_of_nonneg_right hu (sq_nonneg x)]
  rcases le_total 0 v with h|h
  · exact aux v h (abs_le.mp hv).2
  · have e := aux (-v) (neg_nonneg.mpr h) (by linarith [(abs_le.mp hv).1])
    rwa [sin_neg,show -sin v- -v=-(sin v-v) by ring,abs_neg,neg_sq] at e

private theorem rem_cos (v : ℝ) : |cos v-1| ≤ v^2/2 := by
  rw [abs_of_nonpos (sub_nonpos.mpr (cos_le_one v))]
  linarith only [one_sub_sq_div_two_le_cos (x:=v)]

private theorem abs_mul_le {x y v : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ v) :
    |x*y| ≤ v := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans hy

private theorem rem (t v : ℝ) (hv : |v| ≤ 2) :
    |cos (t+v)-cos t+v*sin t| ≤ v^2 ∧ |sin (t+v)-sin t-v*cos t| ≤ v^2 := by
  have h₁ := rem_sin hv
  have h₂ := rem_cos v
  rw [cos_add,sin_add]
  constructor
  · rw [show cos t*cos v-sin t*sin v-cos t+v*sin t =
      cos t*(cos v-1)-sin t*(sin v-v) by ring]
    exact (abs_sub _ _).trans (by
      linarith only [abs_mul_le (abs_cos_le_one t) h₂,abs_mul_le (abs_sin_le_one t) h₁])
  · rw [show sin t*cos v+cos t*sin v-sin t-v*cos t =
      sin t*(cos v-1)+cos t*(sin v-v) by ring]
    exact (abs_add_le _ _).trans (by
      linarith only [abs_mul_le (abs_sin_le_one t) h₂,abs_mul_le (abs_cos_le_one t) h₁])

def wave (x y t : ℝ) := x*cos t+y*sin t

private theorem tangent (x y t v : ℝ) (hv : |v-t| ≤ 2) :
    wave x y t + (v-t)*(y*cos t-x*sin t) ≤
      wave x y v + (|x|+|y|)*(v-t)^2 := by
  have h := rem t (v-t) hv
  rw [show t+(v-t)=v by ring] at h
  have g₁ := mul_le_mul_of_nonneg_left h.1 (abs_nonneg x)
  have g₂ := mul_le_mul_of_nonneg_left h.2 (abs_nonneg y)
  rw [←abs_mul] at g₁ g₂
  unfold wave
  linarith only [(abs_le.mp g₁).1,(abs_le.mp g₂).1]

theorem interpolate {x y t a b M p d : ℝ}
    (h : |x|+|y| ≤ M) (ha : a ≤ t) (hb : t ≤ b) (hd : b-a ≤ 2)
    (lo : p+wave x y a+M*(b-a)^2/4 ≤ d*a)
    (hi : p+wave x y b+M*(b-a)^2/4 ≤ d*b) :
    p+wave x y t ≤ d*t := by
  have hm : 0 ≤ M := le_trans (by positivity) h
  have e := tangent x y t a (abs_le.mpr ⟨by linarith,by linarith⟩)
  have f := tangent x y t b (abs_le.mpr ⟨by linarith,by linarith⟩)
  have h1 : p+wave x y t+(a-t)*(y*cos t-x*sin t)+M*(b-a)^2/4 ≤ d*a+M*(a-t)^2 := by
    linarith only [lo,e,mul_le_mul_of_nonneg_right h (sq_nonneg (a-t))]
  have h2 : p+wave x y t+(b-t)*(y*cos t-x*sin t)+M*(b-a)^2/4 ≤ d*b+M*(b-t)^2 := by
    linarith only [hi,f,mul_le_mul_of_nonneg_right h (sq_nonneg (b-t))]
  rcases (ha.trans hb).eq_or_lt with h'|h'
  · rw [show t=a by linarith]
    simpa [h'] using lo
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h')
  linarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hb),
    mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr ha),
    mul_nonneg (mul_nonneg hm (sub_nonneg.mpr h'.le)) (sq_nonneg (2*t-a-b))]

theorem ticks_allowance {a b : ℤ} (ha : a ≤ b) (hb : b-a ≤ 2880) :
    degrees b-degrees a ≤ 2 ∧
    100000000*5*(degrees b-degrees a)^2/4 ≤ 38*((b:ℝ)-a)^2 := by
  have k : 0 ≤ (b:ℝ)-a := sub_nonneg.mpr (Int.cast_le.mpr ha)
  have v := Int.cast_le (R:=ℝ) |>.mpr hb
  push_cast at v
  have bound : degrees b-degrees a ≤ ((b:ℝ)-a)*546/1000000 := by
    unfold degrees unit
    linarith only [k,mul_le_mul_of_nonneg_left pi_lt_d20.le k]
  exact ⟨by linarith only [bound,v],by
    linarith only [sq_nonneg ((b:ℝ)-a),
      pow_le_pow_left₀ (sub_nonneg.mpr (degrees_mono ha)) bound 2]⟩

end
end ElevenPilot.Short
