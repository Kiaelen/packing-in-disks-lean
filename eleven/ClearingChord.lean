module
public import ClearingFast
@[expose] public section

/-! ## Strict chord estimates for the rotating rectangular supports

Inside a sector of width at most a quarter turn the sine-weighted sum
of the endpoint values reconstructs a sine wave.  Its positive peak
therefore needs a curvature allowance depending only on the proposed
upper bound. A nonpositive upper bound needs no allowance at all.
-/
namespace ElevenPilot.Clearing.Ring
open Real Twelve Short Twelve.Three
noncomputable section
set_option maxHeartbeats 2500000

private theorem weights (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u+v ≤ π/2) :
    sin (u+v) ≤ sin u + sin v ∧
    (1-(u+v)^2/8)*(sin u+sin v) ≤ sin (u+v) := by
  have su := sin_nonneg_of_nonneg_of_le_pi hu (by linarith only [hv,huv,pi_pos])
  have sv := sin_nonneg_of_nonneg_of_le_pi hv (by linarith only [hu,huv,pi_pos])
  constructor
  · rw [sin_add]
    linarith only [mul_le_of_le_one_right su (cos_le_one v),
      mul_le_of_le_one_left sv (cos_le_one u)]
  have p := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ (u+v)/2 by linarith only [hu,hv])
    (by linarith only [huv,pi_pos])
  have c := cos_nonneg_of_mem_Icc (show (u+v)/2 ∈ Set.Icc (-(π/2)) (π/2) from
    ⟨by linarith only [hu,hv,pi_pos],by linarith only [huv,pi_pos]⟩)
  have a : sin u + sin v ≤ 2*sin ((u+v)/2) := by
    rw [Real.sin_add_sin]
    exact mul_le_of_le_one_right (by positivity) (cos_le_one _)
  have m := mul_le_mul_of_nonneg_right (one_sub_sq_div_two_le_cos (x:=(u+v)/2))
    (add_nonneg su sv)
  have e := sin_two_mul ((u+v)/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at e
  linarith only [e,m,mul_le_mul_of_nonneg_right a c]

private theorem wave_at (x y a b t : ℝ) :
    sin (b-t)*wave x y a + sin (t-a)*wave x y b = sin (b-a)*wave x y t := by
  simp only [wave,sin_sub]
  ring

theorem arch {x y a b t d : ℝ}
    (ha : a ≤ t) (hb : t ≤ b) (h : b-a ≤ π/2)
    (lo : wave x y a < d-max 0 d*(b-a)^2/8)
    (hi : wave x y b < d-max 0 d*(b-a)^2/8) : wave x y t < d := by
  have k : 0 ≤ max 0 d*(b-a)^2/8 := by positivity
  rcases ha.eq_or_lt with e | e
  · rw [←e]
    linarith only [lo,k]
  rcases hb.eq_or_lt with f | f
  · rw [f]
    linarith only [hi,k]
  have p := sin_pos_of_pos_of_lt_pi (sub_pos.mpr e) (by linarith only [f,h,pi_pos])
  have q := sin_pos_of_pos_of_lt_pi (sub_pos.mpr f) (by linarith only [e,h,pi_pos])
  have r := sin_pos_of_pos_of_lt_pi (sub_pos.mpr (e.trans f))
    (by linarith only [h,pi_pos])
  have g := add_lt_add (mul_lt_mul_of_pos_left lo q) (mul_lt_mul_of_pos_left hi p)
  rw [wave_at,←add_mul,add_comm (sin (b-t))] at g
  have w := weights _ _ (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
    (by linarith only [h])
  rw [show t-a+(b-t)=b-a by ring] at w
  apply (mul_lt_mul_iff_right₀ r).mp
  rcases le_total 0 d with s | s
  · rw [max_eq_right s] at g
    linarith only [g,mul_le_mul_of_nonneg_right w.2 s]
  · rw [max_eq_left s] at g
    linarith only [g,mul_le_mul_of_nonpos_right w.1 s]

def roof (a b d : ℤ) : ℤ := 100000000*d-4*max 0 d*(b-a)^2

theorem roof_ok {x y t : ℝ} {a b d : ℤ} (hl : degrees a ≤ t) (hu : t ≤ degrees b)
    (hab : a≤b) (h : b-a ≤ 2880)
    (lo : 100000000*wave x y (degrees a) < roof a b d)
    (hi : 100000000*wave x y (degrees b) < roof a b d) : wave x y t < d := by
  have e : degrees b - degrees a ≤ π/2 := by
    rw [←degrees_sub]
    exact (degrees_mono h).trans_eq quarter
  have m := mul_le_mul_of_nonneg_left (ticks_allowance hab h).2
    (le_max_left (0:ℝ) d)
  have n := mul_nonneg (le_max_left (0:ℝ) d) (sq_nonneg ((b:ℝ)-a))
  unfold roof at lo hi
  push_cast at lo hi
  exact arch hl hu e (by linarith only [m,n,lo]) (by linarith only [m,n,hi])

end
end ElevenPilot.Clearing.Ring
