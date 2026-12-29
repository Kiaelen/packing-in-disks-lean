module
public import ElevenMatrix
public import ElevenSwing
@[expose] public section

/-!
## The first separating normal

For a chosen height bin, bound the clockwise displacement from the
first outer center ray to the inner-to-outer separating normal. The
upper bound is checked without evaluating a square root or an inverse
trigonometric function.
-/
namespace ElevenPilot
open Twelve Twelve.Three ElevenOuter Real
namespace StarterPanel

def armTest (t k : ℤ) : Bool :=
  let X := t+50000000
  let C := cosHigh k.toNat
  let S := sinLow k.toNat
  let L := X*S+50000000*C
  decide (k=2880 ∨ (0 ≤ k ∧ k < 2880 ∧ -50000000 < t ∧ t ≤ 115700000 ∧
    0 ≤ L ∧ (221386685^2-(t+100000000)^2)*C^2 ≤ L^2))

def arms (P : Panel) (m : ℕ) : Bool :=
  each P.n (fun i => armTest (P.lower i) (Packed.read m i))

noncomputable section

def R : ℝ := 221386685/10^8

private theorem at_angle {X Y a u : ℝ} (hx : 0 < X) (ha : 0 ≤ a) (ha' : a ≤ π/2)
    (hu : 0 ≤ u) (hu' : u ≤ π/2)
    (hh : X*sin a ≤ Y*cos a) (hb : Y*cos u ≤ X*sin u) : a ≤ u := by
  by_contra! h
  have hc := cos_nonneg_of_mem_Icc (show u ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith,hu'⟩)
  have hd := cos_nonneg_of_mem_Icc (show a ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith only [ha,pi_pos],ha'⟩)
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < a-u by linarith) (by linarith [pi_pos])
  rw [sin_sub] at hs
  linarith only [mul_pos hx hs,mul_le_mul_of_nonneg_right hh hc,mul_le_mul_of_nonneg_right hb hd]

private theorem half {d a h : ℝ} (hd : 1 ≤ d) (ha : |a| ≤ π) (hh : -1/2 < h)
    (hm : h+1/2 ≤ d*cos a) : |a| ≤ π/2 := by
  by_contra! he
  have ht := cos_le_cos_of_nonneg_of_le_pi (by positivity) ha he.le
  rw [cos_abs,cos_pi_div_two] at ht
  linarith only [hm,hh,mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ d) ht]

private theorem arm_arith {t : ℤ} {k : ℕ} (hk : k ≤ 2880)
    (ht : -50000000 < t) (he : ((t:ℝ)/10^8+1)^2+1/4 ≤ R^2)
    (hl : 0 ≤ (t+50000000)*sinLow k+50000000*cosHigh k)
    (hc : (221386685^2-(t+100000000)^2)*(cosHigh k)^2 ≤
      ((t+50000000)*sinLow k+50000000*cosHigh k)^2) :
    (√(R^2-((t:ℝ)/10^8+1)^2)-1/2)*cos (k*unit) ≤
      ((t:ℝ)/10^8+1/2)*sin (k*unit) := by
  let Z := R^2-((t:ℝ)/10^8+1)^2
  have hZ : 1/4 ≤ Z := by unfold Z; linarith only [he]
  have h₁ := sq_sqrt (show 0 ≤ Z by linarith only [hZ])
  have h₂ : 0 ≤ √Z-1/2 := by nlinarith only [h₁,hZ,sqrt_nonneg Z]
  have h₃ : 0 ≤ ((t:ℝ)+50000000)*sinLow k+50000000*cosHigh k := by exact_mod_cast hl
  have h₄ := (Int.cast_le (R:=ℝ)).mpr hc
  push_cast at h₄
  have h₅ : 10^8*√Z*cosHigh k ≤ ((t:ℝ)+50000000)*sinLow k+50000000*cosHigh k := by
    by_contra! h
    have hsq := (sq_lt_sq₀ h₃ (h₃.trans h.le)).mpr h
    rw [mul_pow,mul_pow,h₁] at hsq
    unfold Z R at hsq
    linarith only [h₄,hsq]
  have ht' : 0 ≤ (t:ℝ)+50000000 := by
    have th : (-50000000:ℝ) < t := by exact_mod_cast ht
    linarith only [th]
  change (√Z-1/2)*_ ≤ _
  linarith only [h₅,mul_le_mul_of_nonneg_left (le_cosHigh k hk) h₂,
    mul_le_mul_of_nonneg_left (sinLow_le k hk) ht']

theorem arm_sound {o : Square} {a h : ℝ} {t k : ℤ}
    (ho : Normalized o) (oo : ¬Inner o) (hf : o.far ≤ R^2)
    (hi : Incoming o a h) (hh : -1/2 < h) (hl : (t:ℝ)/10^8 ≤ h)
    (hc : armTest t k = true) : |a-direction o| ≤ degrees k := by
  obtain ⟨d,hd,hx,hy,_⟩ := radial_center ho.folded (le_of_not_gt oo)
  let b := a-o.θ
  let v := a-direction o
  have hcos : d*cos v=cos b*o.a+sin b*o.b := by
    rw [show v=b-beta o.a o.b by unfold v b direction; ring,cos_sub]
    linear_combination cos b * hx + sin b * hy
  have hsin : d*sin v=sin b*o.a-cos b*o.b := by
    rw [show v=b-beta o.a o.b by unfold v b direction; ring,sin_sub]
    linear_combination sin b * hx - cos b * hy
  have hs : h ≤ o.a*cos b+o.b*sin b-(|cos b|+|sin b|)/2 := hi.support
  have hhalf := half hd hi.lift hh (by linarith only [hs,hcos,tax_min b])
  simp only [armTest,decide_eq_true_eq] at hc
  rcases hc with rfl|⟨hk,hk',ht,ht',hn,hp⟩
  · rwa [quarter]
  have ht₁ : -1/2 < (t:ℝ)/10^8 := by
    have ht₂ : (-50000000:ℝ) < t := by exact_mod_cast ht
    linarith
  have ht₂ : (t:ℝ)/10^8 ≤ 6/5 := by
    have h₃ : (t:ℝ) ≤ 115700000 := by exact_mod_cast ht'
    linarith
  have hunit : cos b^2+sin b^2=1 := by rw [add_comm,sin_sq_add_cos_sq]
  have hw : (|o.a|+1/2)^2+(|o.b|+1/2)^2 ≤ R^2 := hf
  have hs' : (t:ℝ)/10^8 ≤ cos b*o.a+sin b*o.b-(|cos b|+|sin b|)/2 := by
    linarith only [hl,hs]
  have hb := swing hunit hw hs' ht₁ ht₂
  have he := swing_wall hunit hw hs' ht₁ ht₂
  rw [show cos b*o.b-sin b*o.a= -(d*sin v) by linarith only [hsin],abs_neg,
    abs_mul,abs_of_nonneg (show 0 ≤ d by linarith),←hcos] at hb
  have hk₀ : k.toNat ≤ 2880 := by omega
  rw [← Int.toNat_of_nonneg hk,degrees_nat]
  refine at_angle (X:=(t:ℝ)/10^8+1/2) (by linarith) (abs_nonneg _) hhalf
    (mul_nonneg (Nat.cast_nonneg _) unit_pos.le) (angle_limit hk₀) ?_
    (arm_arith hk₀ ht he hn hp)
  rw [cos_abs]
  have hsine : sin |v| ≤ |sin v| := by
    rcases le_total 0 v with hv|hv
    · rw [abs_of_nonneg hv]; exact le_abs_self _
    · rw [abs_of_nonpos hv,sin_neg]; exact neg_le_abs _
  apply (mul_le_mul_iff_left₀ (show 0 < d by linarith only [hd])).mp
  change (_*sin |v|)*d ≤ (_*cos v)*d
  have hmul := mul_le_mul_of_nonneg_left hsine
    (show 0 ≤ d*((t:ℝ)/10^8+1/2) from mul_nonneg (by linarith only [hd]) (by linarith only [ht₁]))
  linarith only [hb,hmul]

end
end StarterPanel
end ElevenPilot
