module
public import RimNearCore
public import ClearingGuard

@[expose] public section
/-! ## Analytic support inequalities for the opposite inner anchor

Let e be the angular departure from opposite axes of the two inner
anchors, and d the departure from parallel axes of the final outer
square and its neighboring inner anchor. At nonpositive e the cost
of either separating axis controls the longitudinal excess. At
nonpositive d the wall-adjacent pair has a second-order correction.
-/
namespace ElevenPilot.Clearing.EdgeBound
open Real Twelve Pressure
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
variable {q t g : Square} {e d z : ℝ}

theorem sine {d m k : ℝ} (hl : -m ≤ d) (hu : d ≤ 0)
    (ok : m^2 ≤ 6*(1-k)) : sin d ≤ k*d := by
  have s := neg_nonneg.mpr hu
  have h := sin_ge_sub_cube s
  rw [sin_neg] at h
  have a : (-d)^2 ≤ 6*(1-k) := (pow_le_pow_left₀ s (by linarith) 2).trans ok
  linarith only [h,mul_le_mul_of_nonneg_right a s]

theorem facing (hd : ∀ p, q.inside p → ¬t.inside p)
    (hq : Tight q) (ht : Tight (mirror t))
    (hq₁ : 33/100 ≤ q.a) (hq₂ : 26/100 ≤ q.b)
    (ht₁ : 33/100 ≤ t.a) (ht₂ : t.b ≤ -36/100)
    (a : e=π+t.θ-q.θ) (hl : -26/100 ≤ e) (hu : e ≤ 0) :
    1-q.a-t.a ≤ 72/100*e := by
  have hc : 0 ≤ cos e := by
    linarith only [one_sub_sq_div_two_le_cos (x:=e),mul_le_mul_of_nonpos_right hl hu,hl]
  have hs : e ≤ sin e := by
    have r := sin_le (neg_nonneg.mpr hu)
    rw [sin_neg] at r
    linarith only [r]
  have hS : sin e ≤ 988/1000*e := sine (m:=26/100) (by linarith only [hl]) hu (by norm_num)
  have hn : sin e ≤ 0 := by linarith only [hS,hu]
  have h₀ := tax_min e
  rw [abs_of_nonneg hc,abs_of_nonpos hn] at h₀
  have h₃ := sub_nonneg.mpr (cos_le_one e)
  have hw : -t.b ≤ 658/1000 := ht.Y
  have hv : t.a ≤ 658/1000 := ht.X
  have hu' : 1-cos e ≤ -(13/100)*e := by
    linarith only [one_sub_sq_div_two_le_cos (x:=e),mul_le_mul_of_nonpos_right hl hu]
  have bound {x : ℝ} (hx : 0 ≤ x) (hX : x ≤ 658/1000) :
      0 ≤ cos e*x ∧ cos e*x ≤ 658/1000 ∧ -18/100 ≤ sin e*x ∧ sin e*x ≤ 0 := by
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

theorem outer (n : Rim.NearEnd g q z) (hd : ∀ p, g.inside p → ¬q.inside p)
    {B Y U : ℝ} (hB : q.a ≤ B) (hY : Y ≤ q.b) (hU : U ≤ g.b)
    (a : d=q.θ-g.θ) (hn : sin d ≤ 0) :
    1+q.a-g.a ≤ (B+1/2)*d^2/2+(Y+1/2)*sin d ∨
    1+q.a-g.a ≤ (U+1/2)*sin d := by
  have h₃ := sub_nonneg.mpr (cos_le_one d)
  rcases n.radial a hd with h|h <;> rw [abs_of_nonpos hn] at h
  · left
    linarith only [h,mul_le_mul_of_nonneg_right hB h₃,mul_le_mul_of_nonpos_left hY hn,
      mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x:=d))
        (show 0 ≤ B+1/2 by linarith only [n.left,hB])]
  right
  linarith only [h,h₃,mul_le_mul_of_nonneg_right n.site.x h₃,mul_le_mul_of_nonpos_left hU hn]

theorem correction {p m d e : ℝ}
    (hl : -m ≤ d) (hu : d ≤ 0) (h : -p ≤ e+d) :
    d^2 ≤ -p*d + m*max 0 e := by
  have r := mul_le_mul_of_nonpos_right h hu
  linarith only [r,mul_le_mul_of_nonpos_left (le_max_right 0 e) hu,
    mul_le_mul_of_nonneg_right hl (le_max_left 0 e)]

end
end ElevenPilot.Clearing.EdgeBound
