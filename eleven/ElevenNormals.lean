module
public import ElevenArcSide
@[expose] public section

/-! ## Signed heights and a positive turn at a square -/
namespace ElevenPilot
open Real ElevenOuter
noncomputable section

/-- Minimum projection of a square in its own frame. -/
def support (x y a : ℝ) : ℝ := x*cos a+y*sin a-(|cos a|+|sin a|)/2

theorem tax_min (a : ℝ) : 1 ≤ |cos a|+|sin a| := by
  nlinarith only [sin_sq_add_cos_sq a,sq_abs (cos a),sq_abs (sin a),
    abs_nonneg (cos a), abs_nonneg (sin a),mul_nonneg (abs_nonneg (cos a)) (abs_nonneg (sin a))]

theorem support_cos {x y d β : ℝ} (a : ℝ) (hx : d*cos β=x) (hy : d*sin β=y) :
    support x y a + 1/2 ≤ d*cos (a-β) := by
  rw [support,cos_sub,←hx,←hy]
  linarith only [tax_min a]

theorem support_turn {x y t w α γ : ℝ}
    (hxy : |y| ≤ x) (hn : 1 ≤ x^2+y^2)
    (ha : |α-beta x y| ≤ π) (hg : |γ+beta x y| ≤ π)
    (ht : t ≤ support x y α) (hw : w ≤ support x (-y) γ)
    (hp : -1 < t+w) : α+γ < π := by
  obtain ⟨d,hd,hx,hy,_⟩ := radial_center hxy hn
  have h₁ := support_cos α hx hy
  have h₂ := support_cos (x:=x) (β:=-beta x y) γ (by rw [cos_neg,hx]) (by rw [sin_neg,mul_neg,hy])
  rw [sub_neg_eq_add] at h₂
  by_contra! h
  have hle : π - |γ+beta x y| ≤ |α-beta x y| := by
    linarith only [le_abs_self (γ+beta x y),le_abs_self (α-beta x y),h]
  have hc := cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr hg) ha hle
  rw [cos_pi_sub,cos_abs,cos_abs] at hc
  linarith only [hp,ht,hw,h₁,h₂,mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ d)]

end
end ElevenPilot
