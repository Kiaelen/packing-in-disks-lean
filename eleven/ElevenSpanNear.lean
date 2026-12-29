module

public import ElevenSpanCircle

@[expose] public section

/-! ## Complete auxiliary arcs on the circle of radius 1.49 -/
namespace ElevenOuter.Span
open Real
noncomputable section

private theorem near_open {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x)
    (hn : 1 ≤ x^2+y^2) (hw : (x+1/2)^2+(y+1/2)^2 ≤ (1107/500)^2)
    (hshort : hi x y - lo x y < cap) (hx : 81/100 ≤ x)
    (t : ℝ) (ht : hi x y - halfSpan ≤ t) (ht' : t ≤ lo x y + halfSpan) :
    |R*cos t-x| < 1/2 ∧ |R*sin t-y| < 1/2 := by
  obtain ⟨hs,hU,hL⟩ := near_case hy hxy hn hw hshort hx
  have h : Region (x-1/2) (y-1/2) := ⟨by linarith,by linarith only [hw]⟩
  let l := π/2 - (S (x-1/2)+halfSpan)
  let u := S (y-1/2) + halfSpan
  have hl : 0 ≤ l := sub_nonneg.mpr h.angle.2
  have hu : u ≤ π/2 := h.symm.angle.2
  have hl' : l ≤ t := by unfold l; linarith only [ht,hU]
  have hu' : t ≤ u := by unfold u; linarith only [ht',hL]
  have h1 : |R*cos l-x| < 1/2 ∧ |R*sin l-y| < 1/2 := by
    unfold l
    rw [cos_pi_div_two_sub,sin_pi_div_two_sub]
    simpa only [sub_add_cancel] using h.coords
  have h2 : |R*sin u-y| < 1/2 ∧ |R*cos u-x| < 1/2 := by
    simpa only [sub_add_cancel] using h.symm.coords
  have hp : 0 ≤ R := by norm_num [R]
  have ca := mul_le_mul_of_nonneg_left
    (cos_le_cos_of_nonneg_of_le_pi hl (by linarith [pi_pos]) hl') hp
  have cb := mul_le_mul_of_nonneg_left
    (cos_le_cos_of_nonneg_of_le_pi (hl.trans hl') (by linarith [pi_pos]) hu') hp
  have sa := mul_le_mul_of_nonneg_left
    (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (hu'.trans hu) hl') hp
  have sb := mul_le_mul_of_nonneg_left
    (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hu hu') hp
  rw [abs_lt,abs_lt]
  exact ⟨⟨by linarith only [cb,(abs_lt.mp h2.2).1],by linarith only [ca,(abs_lt.mp h1.1).2]⟩,
    ⟨by linarith only [sa,(abs_lt.mp h1.2).1],by linarith only [sb,(abs_lt.mp h2.1).2]⟩⟩

theorem secondary {x y : ℝ} (hxy : |y| ≤ x)
    (hn : 1 ≤ x^2+y^2) (hw : (x+1/2)^2+(|y|+1/2)^2 ≤ (1107/500)^2)
    (hshort : hi x y - lo x y < cap) (hx : 81/100 ≤ x)
    (t : ℝ) (ht : hi x y - halfSpan ≤ t) (ht' : t ≤ lo x y + halfSpan) :
    |R*cos t-x| < 1/2 ∧ |R*sin t-y| < 1/2 := by
  rw [lo] at hshort ht'
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy] at hxy hw
    exact near_open hy hxy hn hw hshort hx t ht ht'
  · rw [abs_of_nonpos hy] at hxy hw
    have hL : lo x (-y) = -hi x y := by rw [lo,neg_neg]
    have h := near_open (neg_nonneg.mpr hy) hxy (by rwa [neg_sq]) hw
      (by linarith only [hshort,hL]) hx (-t) (by linarith) (by linarith)
    rwa [cos_neg,sin_neg,mul_neg,neg_sub_neg,abs_sub_comm y] at h

theorem side_center {x y : ℝ} (hxy : |y| ≤ x)
    (hn : 1 ≤ x^2+y^2) (hw : (x+1/2)^2+(|y|+1/2)^2 ≤ (1107/500)^2)
    (hshort : hi x y - lo x y < cap) :
    hi x y - halfSpan < beta x y ∧ beta x y < lo x y + halfSpan := by
  have h₁ := one_sided hxy hn hw
  have h₂ := one_sided (x:=x) (y:= -y) (by rwa [abs_neg]) (by rwa [neg_sq]) (by rwa [abs_neg])
  rw [beta_neg] at h₂
  unfold lo cap at hshort
  unfold lo halfSpan
  constructor <;> linarith only [h₁,h₂,hshort,pi_pos]

end
end ElevenOuter.Span
