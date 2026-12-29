module
public import BadgeRidge
@[expose] public section

/-! ## The two potential separating sides of the exceptional pair

The two transverse projections are both too short to serve as
separating axes. The other projections have a known sign.
-/
namespace ElevenPilot.Badge
open Real Twelve Pressure
noncomputable section
set_option maxHeartbeats 2400000

variable {q t u : Square} {b c : Bool}

theorem across (q : Square) (b : Bool) : (face (mirror q) b).b = (face q (!b)).a := by
  cases b <;> rfl

theorem reverse_across (q : Square) (b : Bool) : (face q (!b)).b = (face (mirror q) b).a := by
  cases b <;> simp [face,Three.turn,mirror]

structure Axial (X Y A B e : ℝ) : Prop where
  x : 45/100 ≤ X
  y : -(1/5) ≤ Y
  hi : X ≤ 65701/100000
  hi' : Y ≤ 3/10
  a : 3/10 ≤ A
  b : 3/10 ≤ B
  roof : A+B ≤ 11/10
  amax : A ≤ 658/1000
  bmax : B ≤ 658/1000
  le : -(π/4) ≤ e
  ge : e ≤ π/8
  sat : (1+cos e+|sin e|)/2 ≤ X+B*cos e+A*sin e ∨
    (1+cos e+|sin e|)/2 ≤ B+X*cos e+Y*sin e

private theorem crossing {X Y A B e : ℝ}
    (hx : 45/100 ≤ X) (hy : -(1/5) ≤ Y)
    (hX : X ≤ 65701/100000) (hY : Y ≤ 3/10)
    (ha : 3/10 ≤ A) (hb : 3/10 ≤ B)
    (hA : A ≤ 658/1000) (hB : B ≤ 658/1000)
    (he : -(π/4) ≤ e) (he' : e ≤ π/8) :
    0 ≤ cos e ∧
    -(1+cos e+|sin e|)/2 < X+B*cos e+A*sin e ∧
    -(1+cos e+|sin e|)/2 < B+X*cos e+Y*sin e ∧
    |Y+B*sin e-A*cos e| < (1+cos e+|sin e|)/2 ∧
    |A+X*sin e-Y*cos e| < (1+cos e+|sin e|)/2 := by
  have hc : 7/10 ≤ cos e := by
    have h₁ := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg e) (by linarith [pi_pos])
      (show |e| ≤ π/4 from abs_le.mpr ⟨he,by linarith only [he',pi_pos]⟩)
    rw [cos_abs,cos_pi_div_four] at h₁
    have h₂ : 14/10 ≤ √2 := by nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),sqrt_nonneg 2]
    linarith only [h₁,h₂]
  have ch : 0 ≤ cos e := by linarith only [hc]
  have hs : |sin e| ≤ 4/5 := by
    have h : |sin e| ≤ |e| := abs_sin_le_abs
    linarith only [h,abs_le.mpr (show -(π/4) ≤ e ∧ e ≤ π/4 from
      ⟨he,by linarith only [he',pi_pos]⟩),pi_lt_d20]
  have ht : 1 ≤ cos e+|sin e| := by
    have h := tax_min e
    rwa [abs_of_nonneg ch] at h
  have h₁ : |B*sin e| ≤ 658/1000*|sin e| := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ B by linarith only [hb])]
    exact mul_le_mul_of_nonneg_right hB (abs_nonneg _)
  have h₂ : |A*sin e| ≤ 658/1000*|sin e| := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ A by linarith only [ha])]
    exact mul_le_mul_of_nonneg_right hA (abs_nonneg _)
  have h₃ : |X*sin e| ≤ 658/1000*|sin e| := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ X by linarith only [hx])]
    exact mul_le_mul_of_nonneg_right (by linarith only [hX]) (abs_nonneg _)
  have h₄ : |Y*sin e| ≤ 3/10*|sin e| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith only [hy],hY⟩) (abs_nonneg _)
  refine ⟨ch,?_,?_,abs_lt.mpr ⟨?_,?_⟩,abs_lt.mpr ⟨?_,?_⟩⟩
  · linarith only [ht,hx,(abs_le.mp h₂).1,hs,mul_le_mul_of_nonneg_right hb ch,hc]
  · linarith only [ht,hb,(abs_le.mp h₄).1,hs,mul_le_mul_of_nonneg_right hx ch,hc]
  · linarith only [hy,(abs_le.mp h₁).1,hs,cos_le_one e,mul_le_mul_of_nonneg_right hA ch]
  · linarith only [hY,(abs_le.mp h₁).2,ht,hs,hc,mul_le_mul_of_nonneg_right ha ch]
  · linarith only [ha,(abs_le.mp h₃).1,ht,hs,cos_le_one e,mul_le_mul_of_nonneg_right hY ch]
  · rcases le_total e 0 with hn|hp
    · have h : sin e ≤ 0 := by
        have k := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ -e by linarith only [hn])
          (by linarith only [he,pi_pos])
        rw [sin_neg] at k; linarith only [k]
      linarith only [hA,ht,cos_le_one e,mul_le_mul_of_nonneg_right hy ch,
        mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ X by linarith only [hx]) h]
    · have h : |sin e| ≤ 2/5 := by
        rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hp (by linarith only [he',pi_pos]))]
        linarith only [sin_le hp,he',pi_lt_d20]
      have k := one_sub_sq_div_two_le_cos (x:=e)
      have r := pow_le_pow_left₀ hp (show e ≤ 2/5 by linarith only [he',pi_lt_d20]) 2
      linarith only [k,r,(abs_le.mp h₃).2,hA,h,mul_le_mul_of_nonneg_right hy ch]

theorem Ridge.axial (h : Ridge q t u b c) :
    Axial q.a q.b (face t (!b)).a (face (mirror t) b).a (t.θ-q.θ+axis b-π) := by
  let v := face (mirror t) b
  let e := t.θ-q.θ+axis b-π
  have hi := le_of_lt h.iq.high
  have upper := h.first.upper
  rw [across,add_comm] at upper
  refine ⟨h.x,h.y,hi,h.Y,h.second_low,h.first_low,upper,h.second.X,h.first.X,h.left,h.right,?_⟩
  have hsep : ∀ p, q.inside p → ¬(mirror v).inside p := by
    intro p hp hv
    rw [mirror_inside,show v=face (mirror t) b by rfl,face_inside,mirror_inside] at hv
    simp only [neg_neg,Prod.mk.eta] at hv
    exact h.qt p hp hv
  obtain ⟨hc,p,r,s,w⟩ := crossing h.x h.y hi h.Y h.second_low h.first_low h.second.X
    h.first.X h.left h.right
  have ht := Three.sat hsep
  dsimp only at ht
  have he : (mirror v).θ-q.θ=e+π := by
    change -v.θ-_ = _
    unfold v e
    rw [face_angle]
    simp only [mirror]
    ring
  rw [he,cos_add_pi,sin_add_pi,abs_neg,abs_neg,abs_of_nonneg hc] at ht
  change (1+cos e+|sin e|)/2 ≤ |(-cos e)*v.a-(-sin e)*(-v.b)-q.a| ∨
    (1+cos e+|sin e|)/2 ≤ |(-sin e)*v.a+(-cos e)*(-v.b)-q.b| ∨
    (1+cos e+|sin e|)/2 ≤ |v.a-(-cos e)*q.a-(-sin e)*q.b| ∨
    (1+cos e+|sin e|)/2 ≤ |-v.b+(-sin e)*q.a-(-cos e)*q.b| at ht
  unfold v e at ht
  rw [across] at ht
  rcases ht with a|a|a|a
  · left; rcases le_abs.mp a with a|a <;> linarith only [a,p]
  · rcases le_abs.mp a with a|a <;> linarith only [a,abs_lt.mp s]
  · right; rcases le_abs.mp a with a|a <;> linarith only [a,r]
  · rcases le_abs.mp a with a|a <;> linarith only [a,abs_lt.mp w]

end
end ElevenPilot.Badge
