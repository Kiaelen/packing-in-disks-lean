module
public import BadgeBalance
import all PressureSAT
@[expose] public section

/-! ## Quantitative surplus from the second short band -/
namespace ElevenPilot.Badge
open Real Twelve Pressure
noncomputable section
set_option maxHeartbeats 1800000

variable {q t u : Square} {b c : Bool}

private theorem radial {e : ℝ} (ht : Regular t) (ht' : 3/10 ≤ t.a) (hp : 0 ≤ e)
    (he : e ≤ π/4) (hh : (1+cos e+|sin e|)/2 ≤ q.a+cos e*t.a+sin e*t.b) :
    59/100*e ≤ e+rate*(q.a+t.a-1) := by
  have hs := sin_nonneg_of_nonneg_of_le_pi hp (by linarith only [he,pi_pos])
  rw [abs_of_nonneg hs] at hh
  have h₁ : 1-cos e ≤ 394/1000*e := by
    linarith only [one_sub_sq_div_two_le_cos (x:=e),mul_le_mul_of_nonneg_right
      (show e ≤ 788/1000 by linarith only [he,pi_lt_d20]) hp]
  have h₂ : -(237/1000)*e ≤ q.a+t.a-1 := by
    linarith only [hh,h₁,hp,sin_le hp,mul_le_mul_of_nonneg_right ht.Y hs,
      mul_le_mul_of_nonneg_right ht' (sub_nonneg.mpr (cos_le_one e))]
  linarith only [hp,mul_le_mul_of_nonneg_right rate_bounds.2 hp,
    mul_le_mul_of_nonneg_left h₂ rate_pos.le]

private theorem rise_base (hd : ∀ p, q.inside p → ¬(mirror t).inside p)
    (hq : Regular q) (ht : Regular t) (hq' : 3/10 ≤ q.a) (ht' : 3/10 ≤ t.a)
    (ha : |(mirror t).θ-q.θ-π| ≤ π/4) :
    59/100*((mirror t).θ-q.θ-π) ≤ (mirror t).θ-q.θ-π+rate*(q.a+t.a-1) := by
  let e := (mirror t).θ-q.θ-π
  have he : |e| ≤ π/4 := ha
  rcases le_total 0 e with hp|hp
  · have hc : 7/10 ≤ cos e := by
      have h₁ := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg e) (by linarith [pi_pos]) he
      rw [cos_abs,cos_pi_div_four] at h₁
      have h₂ : 14/10 ≤ √2 := by nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),sqrt_nonneg 2]
      linarith only [h₁,h₂]
    have h₀ : 1 ≤ cos e+|sin e| := by
      have h₁ := tax_min e
      rwa [abs_of_nonneg (show 0 ≤ cos e by linarith only [hc])] at h₁
    obtain ⟨h₁,h₂⟩ := Pressure.axis_bounds hq ht hc (cos_le_one e) (abs_sin_le_one e) h₀
    obtain ⟨h₃,h₄⟩ := Pressure.axis_bounds ht hq hc (cos_le_one e) (abs_sin_le_one e) h₀
    have hh := Three.sat hd
    dsimp only at hh
    rw [show (mirror t).θ-q.θ=e+π by unfold e;ring,cos_add_pi,sin_add_pi,abs_neg,abs_neg,
      abs_of_nonneg (show 0 ≤ cos e by linarith only [hc])] at hh
    change (1+cos e+|sin e|)/2 ≤ |(-cos e)*t.a-(-sin e)*(-t.b)-q.a| ∨
      (1+cos e+|sin e|)/2 ≤ |(-sin e)*t.a+(-cos e)*(-t.b)-q.b| ∨
      (1+cos e+|sin e|)/2 ≤ |t.a-(-cos e)*q.a-(-sin e)*q.b| ∨
      (1+cos e+|sin e|)/2 ≤ |-t.b+(-sin e)*q.a-(-cos e)*q.b| at hh
    rcases hh with hh|hh|hh|hh
    · apply radial ht ht' hp (abs_le.mp he).2
      rcases le_abs.mp hh with hh|hh <;> linarith only [hh,h₁]
    · rcases le_abs.mp hh with hh|hh <;> linarith only [hh,abs_lt.mp h₂]
    · rw [add_comm q.a t.a]
      apply radial hq hq' hp (abs_le.mp he).2
      rcases le_abs.mp hh with hh|hh <;> linarith only [hh,h₃]
    · rcases le_abs.mp hh with hh|hh <;> linarith only [hh,abs_lt.mp h₄]
  · unfold e at hp
    linarith only [hp,sat_price_base hd hq ht ha]

theorem Ridge.rise (h : Ridge q t u b c) :
    let f := u.θ-t.θ+axis (!b)+axis c-π
    59/100*f ≤ f+rate*((face t (!b)).a+(face (mirror u) c).a-1) := by
  let v := face (mirror u) c
  have h₁ : (mirror v).θ-(face t (!b)).θ=u.θ-t.θ+axis (!b)+axis c := by
    change -v.θ-_ = _
    unfold v
    rw [face_angle,face_angle]
    simp only [mirror]
    ring
  have h₂ : ∀ p, (face t (!b)).inside p → ¬(mirror v).inside p := by
    intro p hp hv
    rw [mirror_inside,show v=face (mirror u) c by rfl,face_inside,mirror_inside] at hv
    simp only [neg_neg,Prod.mk.eta] at hv
    exact h.tu p ((face_inside t (!b) p).mp hp) hv
  dsimp only
  rw [←h₁]
  exact rise_base h₂ h.second.toRegular h.third.toRegular h.second_low h.third_low
    (by rw [h₁];exact h.other)

theorem Axial.slope {X Y A B e : ℝ} (h : Axial X Y A B e) (hy : 6/100 ≤ Y) :
    19/100*e ≤ e+rate*(X+B-1) ∧ 65/100*e ≤ e+rate*(X+B-1) := by
  rcases le_total 0 e with hp|hp
  · constructor <;> linarith only [hp,mul_le_mul_of_nonneg_right rate_bounds.2 hp,
      mul_le_mul_of_nonneg_left (h.nonnegative hp) rate_pos.le]
  have hn : 0 ≤ -e := by linarith only [hp]
  have hu : -e ≤ 4/5 := by linarith only [h.le,pi_lt_d20]
  have hd : 476/1000*(-e) ≤ X+B-1 := by
    rcases h.decrease hp with ht|ht
    · linarith only [ht,hn]
    have h₁ := sin_nonneg_of_nonneg_of_le_pi hn (by linarith only [hu,pi_gt_d20])
    have h₂ : 89/100*(-e) ≤ sin (-e) := by
      linarith only [sin_ge_sub_cube hn,hn,mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hn hu 2) hn]
    linarith only [ht,h₂,hn,one_sub_sq_div_two_le_cos (x:=-e),
      mul_le_mul_of_nonneg_right hu hn,mul_le_mul_of_nonneg_right hy h₁,
      mul_le_mul_of_nonneg_right h.x (sub_nonneg.mpr (cos_le_one (-e)))]
  constructor <;> linarith only [hn,mul_le_mul_of_nonneg_right rate_bounds.1 hn,
    mul_le_mul_of_nonneg_left hd rate_pos.le]

end
end ElevenPilot.Badge
