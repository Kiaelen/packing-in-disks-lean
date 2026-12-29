module
public import RimNearU
@[expose] public section

/-! ## The two radial inequalities in a narrow chart -/
namespace ElevenPilot.Clearing.Nearby
open Real Twelve Pressure
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {q t g : Square} {e d z : ℝ}

private theorem trig (hl : -12/100 ≤ e) (hu : e ≤ 0) :
    0 ≤ cos e ∧ e ≤ sin e ∧ sin e ≤ 9975/10000*e ∧ 1 ≤ cos e-sin e := by
  have h : 0 ≤ -e := neg_nonneg.mpr hu
  have hh : -e ≤ 12/100 := by linarith only [hl]
  have hc : 0 ≤ cos e := by nlinarith only [hl,hu,one_sub_sq_div_two_le_cos (x:=e)]
  have ht := sin_le h
  have hs := sin_ge_sub_cube h
  rw [sin_neg] at ht hs
  have he : sin e ≤ 9975/10000*e := by
    linarith only [hs,hu,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h hh 2) h]
  have h₀ := tax_min e
  rw [abs_of_nonneg hc,abs_of_nonpos (by linarith only [he,hu] : sin e ≤ 0)] at h₀
  exact ⟨hc,by linarith only [ht],he,by linarith only [h₀]⟩

theorem anchors (hd : ∀ p, q.inside p → ¬t.inside p)
    (hq : Tight q) (ht : Tight (mirror t))
    (hq₁ : 49/100 ≤ q.a) (hq₂ : 26/100 ≤ q.b)
    (ht₁ : 45/100 ≤ t.a) (ht₂ : t.b ≤ -52/100)
    (a : e=π+t.θ-q.θ) (hl : -8/100 ≤ e) (hu : e ≤ 0) :
    1-q.a-t.a ≤ 752/1000*e := by
  obtain ⟨hc,hs,hS,h₀⟩ := trig (by linarith only [hl] : -12/100 ≤ e) hu
  have hn : sin e ≤ 0 := by linarith only [hS,hu]
  have h₃ := sub_nonneg.mpr (cos_le_one e)
  have hw : -t.b ≤ 658/1000 := ht.Y
  have hv : t.a ≤ 658/1000 := ht.X
  have hu' : 1-cos e ≤ -(4/100)*e := by
    linarith only [one_sub_sq_div_two_le_cos (x:=e),mul_le_mul_of_nonpos_right hl hu]
  have bound {x : ℝ} (hx : 0 ≤ x) (hX : x ≤ 658/1000) :
      0 ≤ cos e*x ∧ cos e*x ≤ 658/1000 ∧ -6/100 ≤ sin e*x ∧ sin e*x ≤ 0 := by
    refine ⟨mul_nonneg hc hx,(mul_le_of_le_one_left hx (cos_le_one e)).trans hX,
      ?_,mul_nonpos_of_nonpos_of_nonneg hn hx⟩
    linarith only [mul_le_mul_of_nonpos_left hX hn,hs,hl]
  obtain ⟨p₁,p₂,p₃,p₄⟩ := bound (by linarith only [hq₁]) hq.X
  obtain ⟨r₁,r₂,r₃,r₄⟩ := bound (by linarith only [hq₂]) hq.Y
  obtain ⟨v₁,v₂,v₃,v₄⟩ := bound (by linarith only [ht₁]) hv
  obtain ⟨w₁,w₂,w₃,w₄⟩ := bound (by linarith only [ht₂]) hw
  have hh := Three.sat hd
  dsimp only at hh
  rw [show t.θ-q.θ=e-π by linarith only [a],cos_sub_pi,sin_sub_pi,abs_neg,abs_neg,
    abs_of_nonneg hc,abs_of_nonpos hn] at hh
  rcases hh with h|h|h|h
  · rcases le_abs.mp h with h|h
    · linarith only [h,h₀,v₁,w₃,hq₁]
    · linarith only [h,hu,hu',hS,mul_le_mul_of_nonneg_right ht₁ h₃,
        mul_le_mul_of_nonpos_left ht₂ hn]
  · rcases le_abs.mp h with h|h <;> linarith only [h,h₀,v₃,v₄,w₁,w₂,hq₂,hq.Y]
  · rcases le_abs.mp h with h|h
    · linarith only [h,hu,hu',hS,mul_le_mul_of_nonneg_right hq₁ h₃,
        mul_le_mul_of_nonpos_left hq₂ hn]
    · linarith only [h,h₀,p₁,r₃,ht₁]
  · rcases le_abs.mp h with h|h <;> linarith only [h,h₀,p₃,p₄,r₁,r₂,ht₂,hw]

theorem radial (n : Rim.NearEnd g q z) (hd : ∀ p, g.inside p → ¬q.inside p)
    (hq₁ : q.a ≤ 55/100) (hq₂ : 284/1000 ≤ q.b) (hg : 36/100 ≤ g.b)
    (a : d=q.θ-g.θ) (hl : -12/100 ≤ d) (hu : d ≤ 0) :
    1+q.a-g.a ≤ 715/1000*d ∧
    (-55/1000 ≤ d → 1+q.a-g.a ≤ 752/1000*d) := by
  obtain ⟨_,_,hs,_⟩ := trig hl hu
  have hn : sin d ≤ 0 := by linarith only [hs,hu]
  have h₃ := sub_nonneg.mpr (cos_le_one d)
  have h₄ := one_sub_sq_div_two_le_cos (x:=d)
  have h₅ := mul_le_mul_of_nonneg_right hq₁ h₃
  have h₆ := mul_le_mul_of_nonpos_left hq₂ hn
  have h₇ := mul_le_mul_of_nonneg_right n.site.x h₃
  have h₈ := mul_le_mul_of_nonpos_left hg hn
  rcases n.radial a hd with h|h <;> rw [abs_of_nonpos hn] at h
  · constructor
    · linarith only [h,hs,h₄,h₅,h₆,hu,mul_le_mul_of_nonpos_right hl hu]
    · intro hj
      linarith only [h,hs,h₄,h₅,h₆,hu,mul_le_mul_of_nonpos_right hj hu]
  · constructor
    · linarith only [h,hs,h₃,h₇,h₈,hu]
    · intro _
      linarith only [h,hs,h₃,h₇,h₈,hu]

end
end ElevenPilot.Clearing.Nearby
