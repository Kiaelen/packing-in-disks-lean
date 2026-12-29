module

public import DiskTwelveCore

@[expose] public section

/-!
# The angular range of a square above a supporting line

The extremal transverse displacement occurs in axis-aligned
coordinates. The argument rescales the radial and transverse
projections together and bounds the loss in the one-norm term.
-/
namespace ElevenPilot
open Real
noncomputable section

private theorem rescale (X Y j a b c : ℝ) (hX : 0 < X) (hX' : X ≤ 2)
    (hY : 0 ≤ Y) (hj : 0 ≤ j) (ha : (1+j)*X ≤ a)
    (hb : (1+j)*Y ≤ b) (hc : a+b ≤ (1+2*j*X)*c) :
    (X+1/2)^2 + (Y+1/2)^2 + b^2 ≤ a^2+b^2+c+1/2 + ((1+j)*Y)^2 := by
  have h₁ : (2*X-1)*(X+Y) ≤ 2*(X^2+Y^2) := by
    linarith only [sq_nonneg (2*Y-X),mul_nonneg hX.le (sub_nonneg.mpr hX'),hY]
  have h₂ : X+Y ≤ c+2*j*(X^2+Y^2) := by
    have hm : 0 < 1+2*j*X := by positivity
    apply (mul_le_mul_iff_left₀ hm).mp
    have h₃ := mul_le_mul_of_nonneg_right
      (show 1 ≤ 1+2*j*X by linarith only [show 0 ≤ 2*j*X by positivity])
      (show 0 ≤ 2*j*(X^2+Y^2) by positivity)
    linarith only [ha,hb,hc,h₃,mul_le_mul_of_nonneg_left h₁ hj]
  have h₄ := pow_le_pow_left₀ (by positivity) ha 2
  linarith only [h₂,h₄,sq_nonneg (j*X),sq_nonneg (j*Y)]

private theorem geometry (x y u v h R : ℝ)
    (hu : u^2+v^2=1) (hw : (|x|+1/2)^2+(|y|+1/2)^2 ≤ R^2)
    (hh : h ≤ u*x+v*y-(|u|+|v|)/2) (hl : -(1:ℝ)/2 < h) (hh' : h ≤ 6/5) :
    ∃ j : ℝ, 0 ≤ j ∧ (1+j)*(h+1/2) ≤ u*x+v*y ∧
      ∀ Y : ℝ, 0 ≤ Y → (1+j)*Y ≤ |u*y-v*x| →
      (h+1)^2+(Y+1/2)^2 + |u*y-v*x|^2 ≤ R^2 + ((1+j)*Y)^2 := by
  have hX : 0 < h+1/2 := by linarith
  have hm : 1 ≤ |u|+|v| := by
    nlinarith only [hu,sq_abs u,sq_abs v,abs_nonneg u,abs_nonneg v,
      mul_nonneg (abs_nonneg u) (abs_nonneg v)]
  let j := ((|u|+|v|-1)/2)/(h+1/2)
  have hj : 0 ≤ j := div_nonneg (by linarith) hX.le
  have he : 1+2*j*(h+1/2) = |u|+|v| := by
    have ht : j*(h+1/2) = (|u|+|v|-1)/2 := div_mul_cancel₀ _ hX.ne'
    linarith only [ht]
  have ha : (1+j)*(h+1/2) ≤ u*x+v*y := by linarith only [hh,he]
  have hc : u*x+v*y+|u*y-v*x| ≤ (1+2*j*(h+1/2))*(|x|+|y|) := by
    rw [he]
    have h₁ := le_abs_self (u*x)
    have h₂ := le_abs_self (v*y)
    have h₃ := abs_sub (u*y) (v*x)
    simp only [abs_mul] at h₁ h₂ h₃
    linarith only [h₁,h₂,h₃]
  have hs : (u*x+v*y)^2+|u*y-v*x|^2=x^2+y^2 := by
    rw [sq_abs]
    linear_combination (x^2+y^2)*hu
  refine ⟨j,hj,ha,fun Y hY hb => ?_⟩
  have ht := rescale _ Y _ _ _ _ hX (by linarith) hY hj ha hb hc
  linarith only [hw,hs,ht,sq_abs x,sq_abs y]

theorem swing_wall {x y u v h R : ℝ}
    (hu : u^2+v^2=1) (hw : (|x|+1/2)^2+(|y|+1/2)^2 ≤ R^2)
    (hh : h ≤ u*x+v*y-(|u|+|v|)/2) (hl : -(1:ℝ)/2 < h) (hh' : h ≤ 6/5) :
    (h+1)^2+1/4 ≤ R^2 := by
  obtain ⟨j,_,_,he⟩ := geometry x y u v h R hu hw hh hl hh'
  have ht := he 0 le_rfl (by rw [mul_zero]; exact abs_nonneg _)
  linarith only [ht,sq_nonneg |u*y-v*x|]

theorem swing {x y u v h R : ℝ}
    (hu : u^2+v^2=1) (hw : (|x|+1/2)^2+(|y|+1/2)^2 ≤ R^2)
    (hh : h ≤ u*x+v*y-(|u|+|v|)/2) (hl : -(1:ℝ)/2 < h) (hh' : h ≤ 6/5) :
    (h+1/2)*|u*y-v*x| ≤ (Real.sqrt (R^2-(h+1)^2)-1/2)*(u*x+v*y) := by
  obtain ⟨j,hj,ha,he⟩ := geometry x y u v h R hu hw hh hl hh'
  let Y := Real.sqrt (R^2-(h+1)^2)-1/2
  have hbound := swing_wall hu hw hh hl hh'
  have hs : (Y+1/2)^2 = R^2-(h+1)^2 := by
    unfold Y
    rw [sub_add_cancel,Real.sq_sqrt (by linarith only [hbound])]
  have hY : 0 ≤ Y := by
    have h₁ : 0 ≤ Y + 1/2 := by unfold Y; rw [sub_add_cancel]; positivity
    nlinarith only [hbound,hs,h₁]
  have hb : |u*y-v*x| ≤ (1+j)*Y := by
    by_contra! hn
    have hlt := (sq_lt_sq₀ (by positivity) (abs_nonneg _)).mpr hn
    linarith only [hs,he Y hY hn.le,hlt]
  change _ ≤ Y * _
  linarith only [mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ h+1/2),
    mul_le_mul_of_nonneg_left ha hY]

end
end ElevenPilot
