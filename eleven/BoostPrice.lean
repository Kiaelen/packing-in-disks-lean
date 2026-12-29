module
public import RimEnds
@[expose] public section

/-! # A sharper rate for positive shortfall
The upper bound on the unused angle strengthens the necessary
condition for separating the two ends of the short chain. -/
namespace ElevenPilot.Pressure.Boost
open Real Twelve
noncomputable section
set_option maxHeartbeats 2100000
private theorem axis_bounds {q t : Square} {c s : ℝ}
    (hq : Regular q) (ht : Regular t)
    (hc : 7/10 ≤ c) (hc' : c ≤ 1) (hs : |s| ≤ 1)
    (h₀ : 1 ≤ c+|s|) :
    -(1+c+|s|)/2 < q.a+c*t.a+s*t.b ∧ |q.b+s*t.a-c*t.b| < (1+c+|s|)/2 := by
  have h₁ : |s*t.b| ≤ |s| * (658/1000) := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ t.b by linarith only [ht.y])]
    exact mul_le_mul_of_nonneg_left ht.Y (abs_nonneg s)
  have h₂ : |s*t.a| ≤ |s| * (658/1000) := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ t.a by linarith only [ht.x])]
    exact mul_le_mul_of_nonneg_left ht.X (abs_nonneg s)
  have hn : 0 ≤ c := by linarith only [hc]
  obtain ⟨ha,hb⟩ := abs_le.mp h₂
  refine ⟨?_,abs_lt.mpr ⟨?_,?_⟩⟩
  · linarith only [hq.x,h₀,(abs_le.mp h₁).1,hs,mul_le_mul_of_nonneg_left ht.x hn,hc]
  · linarith only [hq.y,ha,hc',hs,mul_le_mul_of_nonneg_left ht.Y hn]
  · linarith only [hq.Y,hb,hc,hs,mul_le_mul_of_nonneg_left ht.y hn]


private theorem shortfall {q t : Square} {e : ℝ} (ht : Regular t)
    (he : |e| ≤ π/4) (hp : 0 ≤ e)
    (hh : (1+cos e+|sin e|)/2 ≤ q.a+cos e*t.a+sin e*t.b) :
    1-q.a-t.a ≤ 158/1000*e+15/100*e^2 := by
  have hs := sin_nonneg_of_nonneg_of_le_pi hp (by linarith only [(abs_le.mp he).2,pi_pos])
  rw [abs_of_nonneg hs] at hh
  nlinarith only [hh,sin_le hp,one_sub_sq_div_two_le_cos (x:=e),
    mul_le_mul_of_nonneg_right ht.Y hs,
    mul_le_mul_of_nonneg_right ht.x (sub_nonneg.mpr (cos_le_one e))]

theorem demand_base {q t : Square}
    (hd : ∀ p, q.inside p → ¬(mirror t).inside p)
    (hq : Regular q) (ht : Regular t)
    (ha : |(mirror t).θ-q.θ-π| ≤ π/4)
    (hsum : (mirror t).θ-q.θ-π+rate*(q.a+t.a-1) ≤ tick 2048) :
    π ≤ (mirror t).θ-q.θ+11/2*(q.a+t.a-1) := by
  let e := (mirror t).θ-q.θ-π
  have he : |e| ≤ π/4 := ha
  have hc : 7/10 ≤ cos e := by
    have h₁ := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg e) (by linarith [pi_pos]) he
    rw [cos_abs,cos_pi_div_four] at h₁
    have h₂ : 14/10 ≤ √2 := by nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),sqrt_nonneg 2]
    linarith only [h₁,h₂]
  have h₀ : 1 ≤ cos e+|sin e| := by
    have h₁ := tax_min e
    rwa [abs_of_nonneg (show 0 ≤ cos e by linarith only [hc])] at h₁
  obtain ⟨h₁,h₂⟩ := axis_bounds hq ht hc (cos_le_one e) (abs_sin_le_one e) h₀
  obtain ⟨h₃,h₄⟩ := axis_bounds ht hq hc (cos_le_one e) (abs_sin_le_one e) h₀
  have hh := Three.sat hd
  dsimp only at hh
  rw [show (mirror t).θ-q.θ=e+π by unfold e; ring,cos_add_pi,sin_add_pi,abs_neg,abs_neg,
    abs_of_nonneg (show 0 ≤ cos e by linarith only [hc])] at hh
  change (1+cos e+|sin e|)/2 ≤ |(-cos e)*t.a-(-sin e)*(-t.b)-q.a| ∨
    (1+cos e+|sin e|)/2 ≤ |(-sin e)*t.a+(-cos e)*(-t.b)-q.b| ∨
    (1+cos e+|sin e|)/2 ≤ |t.a-(-cos e)*q.a-(-sin e)*q.b| ∨
    (1+cos e+|sin e|)/2 ≤ |-t.b+(-sin e)*q.a-(-cos e)*q.b| at hh

  have hsum' : e+rate*(q.a+t.a-1) ≤ 35/1000 := by
    refine hsum.trans ?_
    norm_num [tick,turnUnit]; linarith only [pi_lt_d20]
  have hp : 0 ≤ e+rate*(q.a+t.a-1) := by
    unfold e; linarith only [sat_price_base hd hq ht ha]
  suffices 0 ≤ e+11/2*(q.a+t.a-1) by unfold e at this; linarith only [this]
  rcases le_total 0 (q.a+t.a-1) with h|h
  · linarith only [hp,h,mul_le_mul_of_nonneg_right rate_bounds.2 h]
  have hn : 0 ≤ e := by linarith only [hp,mul_nonpos_of_nonneg_of_nonpos rate_pos.le h]
  have hs : 1-q.a-t.a ≤ 158/1000*e+15/100*e^2 := by
    rcases hh with hh|hh|hh|hh
    · apply shortfall ht he hn
      rcases le_abs.mp hh with hh|hh <;> linarith only [hh,h₁]
    · rcases le_abs.mp hh with hh|hh <;> linarith only [hh,abs_lt.mp h₂]
    · rw [show 1-q.a-t.a=1-t.a-q.a by ring]
      apply shortfall hq he hn
      rcases le_abs.mp hh with hh|hh <;> linarith only [hh,h₃]
    · rcases le_abs.mp hh with hh|hh <;> linarith only [hh,abs_lt.mp h₄]
  have hq₀ : e ≤ 4/5 := by linarith only [(abs_le.mp he).2,pi_lt_d20]
  have hq₁ : e ≤ 7/100 := by
    nlinarith only [hs,hsum',hn,mul_le_mul_of_nonneg_right hq₀ hn,
      mul_le_mul_of_nonpos_right rate_bounds.2 h]
  nlinarith only [hs,hn,mul_le_mul_of_nonneg_right hq₁ hn]

theorem demand {q t : Square} {b c : Bool}
    (hd : ∀ p, q.inside p → ¬t.inside p) (hq : Regular (face q b))
    (ht : Regular (face (mirror t) c)) (ha : |t.θ-q.θ+axis b+axis c-π| ≤ π/4)
    (hsum : Seam.residual q t b c ≤ tick 2048) :
    π ≤ t.θ-q.θ+axis b+axis c+11/2*((face q b).a+(face (mirror t) c).a-1) := by
  let v := face (mirror t) c
  have h₁ : (mirror v).θ-(face q b).θ=t.θ-q.θ+axis b+axis c := by
    change -v.θ-_ = _
    unfold v
    rw [face_angle,face_angle]
    simp only [mirror]
    ring
  have h₂ : ∀ p, (face q b).inside p → ¬(mirror v).inside p := by
    intro p hp hv
    rw [mirror_inside,show v=face (mirror t) c by rfl,face_inside,mirror_inside] at hv
    simp only [neg_neg,Prod.mk.eta] at hv
    exact hd p ((face_inside q b p).mp hp) hv
  rw [←h₁] at ha ⊢
  apply demand_base h₂ hq ht ha
  rw [h₁]
  unfold Seam.residual Seam.fee at hsum
  unfold v
  linarith only [hsum]

end
end ElevenPilot.Pressure.Boost
