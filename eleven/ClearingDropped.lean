module
public import ClearingMix
@[expose] public section

/-! ## A transverse bound below the central angular band -/
namespace ElevenPilot.Clearing.Dropped
open Real Twelve Pressure Pressure.Rim StarterPanel
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
variable {u q t g : Square} {a d e z : ℝ}

private theorem from_anchor (hp : 0 ≤ a) (hl : a ≤ 595/1000)
    (hq : 45/100 ≤ q.a) (hQ : q.a ≤ 608/1000)
    (hy : 0 ≤ q.b) (hY : q.b ≤ 23/100)
    (hu : InnerBounds u) (hr : -4/100 ≤ u.b) (hR : u.b ≤ 15/100)
    (ed : ∀ p, q.inside p → ¬u.inside p) (eq : u.θ-q.θ=-a-π/2) :
    (1+cos a+sin a)/2 ≤ u.a+sin a*q.a+cos a*q.b := by
  have hc : 0 ≤ cos a := by
    nlinarith only [hp,hl,one_sub_sq_div_two_le_cos (x:=a)]
  have hs := sin_nonneg_of_nonneg_of_le_pi hp (by linarith only [hl,pi_gt_d20])
  have h₀ := tax_min a
  rw [abs_of_nonneg hc,abs_of_nonneg hs] at h₀
  have hc' := cos_le_one a
  have hs' := (sin_le hp).trans hl
  have hx : 0 ≤ q.a := by linarith only [hq]
  have hx' : 0 ≤ u.a := by linarith only [hu.low]
  have h₁ : 0 ≤ sin a*u.a ∧ sin a*u.a ≤ 595/1000*(65701/100000) :=
    ⟨mul_nonneg hs hx',mul_le_mul hs' hu.high.le hx' (by norm_num)⟩
  have h₂ : -4/100 ≤ cos a*u.b ∧ cos a*u.b ≤ 15/100 := by
    constructor <;> linarith only [hc',mul_le_mul_of_nonneg_left hr hc,mul_le_mul_of_nonneg_left hR hc]
  have h₃ : 0 ≤ cos a*u.a ∧ cos a*u.a ≤ 65701/100000 :=
    ⟨mul_nonneg hc hx',(mul_le_of_le_one_left hx' hc').trans hu.high.le⟩
  have h₄ : -4/100 ≤ sin a*u.b ∧ sin a*u.b ≤ 595/1000*(15/100) := by
    constructor <;> linarith only [hs',mul_le_mul_of_nonneg_left hr hs,mul_le_mul_of_nonneg_left hR hs]
  have h₅ : 0 ≤ cos a*q.a ∧ cos a*q.a ≤ 608/1000 :=
    ⟨mul_nonneg hc hx,(mul_le_of_le_one_left hx hc').trans hQ⟩
  have h₆ : 0 ≤ sin a*q.b ∧ sin a*q.b ≤ 23/100 :=
    ⟨mul_nonneg hs hy,(mul_le_of_le_one_left hy (sin_le_one a)).trans hY⟩
  have e := Three.sat ed
  dsimp only at e
  rw [eq,cos_sub_pi_div_two,sin_sub_pi_div_two,cos_neg,sin_neg,abs_neg,abs_neg,
    abs_of_nonneg hs,abs_of_nonneg hc] at e
  rcases e with k|k|k|k
  · rcases le_abs.mp k with k|k <;> linarith only [k,h₁,h₂,hq,hQ,h₀,hs,hs',one_sub_sq_div_two_le_cos (x:=a),
      pow_le_pow_left₀ hp hl 2,mul_le_mul_of_nonneg_left hu.high.le hs]
  · rcases le_abs.mp k with k|k <;> linarith only [k,h₃,h₄,hy,hY,h₀]
  · rcases le_abs.mp k with k|k <;> linarith only [k,h₀,mul_nonneg hs hx,mul_nonneg hc hy,hx']
  · rcases le_abs.mp k with k|k <;> linarith only [k,h₅,h₆,hr,hR,h₀]

theorem offset (hp : 0 ≤ a) (hl : a ≤ 595/1000)
    (hq : 45/100 ≤ q.a) (hQ : q.a ≤ 608/1000) (hy : 0 ≤ q.b)
    (hu : InnerBounds u) (hr : -4/100 ≤ u.b) (hR : u.b ≤ 15/100)
    (ed : ∀ p, q.inside p → ¬u.inside p) (eq : u.θ-q.θ=-a-π/2) :
    23/100 ≤ q.b := by
  by_contra! hj
  have he := from_anchor hp hl hq hQ hy hj.le hu hr hR ed eq
  have hc : 0 ≤ cos a := by
    nlinarith only [hp,hl,one_sub_sq_div_two_le_cos (x:=a)]
  have hs := sin_nonneg_of_nonneg_of_le_pi hp (by linarith only [hl,pi_gt_d20])
  linarith only [he,hu.high,mul_le_mul_of_nonneg_left hj.le hc,
    mul_le_mul_of_nonneg_left hQ hs,(sin_le hp).trans hl,
    one_sub_sq_div_two_le_cos (x:=a),pow_le_pow_left₀ hp hl 2]

private theorem trig (hl : -24/100 ≤ e) (hu : e ≤ 0) :
    0 ≤ cos e ∧ e ≤ sin e ∧ sin e ≤ 99/100*e ∧ 1 ≤ cos e-sin e := by
  have h : 0 ≤ -e := neg_nonneg.mpr hu
  have hh : -e ≤ 24/100 := by linarith only [hl]
  have hc : 0 ≤ cos e := by nlinarith only [hl,hu,one_sub_sq_div_two_le_cos (x:=e)]
  have ht := sin_le h
  have hs := sin_ge_sub_cube h
  rw [sin_neg] at ht hs
  have he : sin e ≤ 99/100*e := by
    linarith only [hs,hu,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h hh 2) h]
  have h₀ := tax_min e
  rw [abs_of_nonneg hc,abs_of_nonpos (by linarith only [he,hu] : sin e ≤ 0)] at h₀
  exact ⟨hc,by linarith only [ht],he,by linarith only [h₀]⟩

theorem anchors (hd : ∀ p, q.inside p → ¬t.inside p)
    (hq : Tight q) (ht : Tight (mirror t))
    (hq₁ : 45/100 ≤ q.a) (hq₂ : 23/100 ≤ q.b)
    (ht₁ : 49/100 ≤ t.a) (ht₂ : t.b ≤ -40/100)
    (a : e=π+t.θ-q.θ) (hl : -18/100 ≤ e) (hu : e ≤ 0) :
    1-q.a-t.a ≤ 63/100*e := by
  obtain ⟨hc,hs,hS,h₀⟩ := trig (by linarith only [hl] : -24/100 ≤ e) hu
  have hn : sin e ≤ 0 := by linarith only [hS,hu]
  have h₃ := sub_nonneg.mpr (cos_le_one e)
  have hw : -t.b ≤ 658/1000 := ht.Y
  have hv : t.a ≤ 658/1000 := ht.X
  have hu' : 1-cos e ≤ -(9/100)*e := by
    linarith only [one_sub_sq_div_two_le_cos (x:=e),mul_le_mul_of_nonpos_right hl hu]
  have bound {x : ℝ} (hx : 0 ≤ x) (hX : x ≤ 658/1000) :
      0 ≤ cos e*x ∧ cos e*x ≤ 658/1000 ∧ -12/100 ≤ sin e*x ∧ sin e*x ≤ 0 := by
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
    (hq₁ : q.a ≤ 581/1000) (hq₂ : 23/100 ≤ q.b) (hg : 23/100 ≤ g.b)
    (a : d=q.θ-g.θ) (hl : -24/100 ≤ d) (hu : d ≤ 0) :
    1+q.a-g.a ≤ 59/100*d ∧ (-20/100 ≤ d → 614/1000*d ≥ 1+q.a-g.a) := by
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
    · intro hL
      linarith only [h,hs,h₄,h₅,h₆,hu,mul_le_mul_of_nonpos_right hL hu]
  · constructor
    · linarith only [h,hs,h₃,h₇,h₈,hu]
    · intro _
      linarith only [h,hs,h₃,h₇,h₈,hu]

end
end ElevenPilot.Clearing.Dropped
