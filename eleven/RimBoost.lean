module
public import RimSharper
@[expose] public section

/-!
# A supporting inequality from square seven to its adjacent anchor

The forward and reverse clocks tie the angular difference to the first
coordinate of the anchor. We can then rule out the two transverse
separating axes, and use the wall to control either radial axis.
-/
namespace ElevenPilot.Pressure.Rim
open Real Twelve StarterPanel
noncomputable section
set_option maxHeartbeats 2500000

structure NearEnd (o q : Square) (z : ℝ) : Prop where
  site : Seven o z
  far : o.far ≤ R^2
  regular : Regular q
  left : 33/100 ≤ q.a
  shift : π+rate*(q.a-3/2)-tick 2048 ≤ q.θ-z ∧ q.θ-z ≤ π+rate*(q.a-3/2)

namespace NearEnd
variable {o q : Square} {z e : ℝ}

theorem outer_wall (h : NearEnd o q z) :
    (o.a+1/2)^2+(o.b+1/2)^2 ≤ (221386685/100000000:ℝ)^2 := by
  have g := h.far
  rw [Square.far,abs_of_nonneg (by linarith only [h.site.x] : 0 ≤ o.a),
    abs_of_nonneg (by linarith only [h.site.y] : 0 ≤ o.b)] at g
  norm_num [R] at g ⊢
  exact g

theorem wall_linear (h : NearEnd o q z) :
    100400*o.a+49152*o.b ≤ 172704 ∧ o.a+68/100*(o.b-3/4) ≤ 133/100 := by
  constructor
  · by_contra! hn
    have hh := pow_lt_pow_left₀ (show (247480:ℝ) < 100400*(o.a+1/2)+49152*(o.b+1/2)
      by linarith only [hn]) (by norm_num) (by decide : 2≠0)
    linarith only [h.outer_wall,hh,sq_nonneg (49152*(o.a+1/2)-100400*(o.b+1/2))]
  · by_contra! hn
    have hh := pow_lt_pow_left₀ (show (268:ℝ) < 100*(o.a+1/2)+68*(o.b+1/2)
      by linarith only [hn]) (by norm_num) (by decide : 2≠0)
    linarith only [h.outer_wall,hh,sq_nonneg (68*(o.a+1/2)-100*(o.b+1/2))]

theorem load (h : NearEnd o q z) :
    q.θ-o.θ+rate*(o.a-q.a-1) ≤ 48/1000 := by
  have h₀ := mul_le_mul_of_nonneg_right h.wall_linear.1 turnUnit_pos.le
  have h₁ := h.site.lower
  obtain ⟨_,h₂⟩ := h.shift
  have h₃ : turnUnit ≤ 31416/10000/184320 := by
    norm_num [turnUnit]; linarith only [pi_lt_d20]
  have h₄ : π = 184320*turnUnit := by unfold turnUnit; ring
  norm_num [rate,tick] at h₁ h₂ ⊢
  linarith only [h₀,h₁,h₂,h₃,h₄]

theorem control (h : NearEnd o q z) (he : e=q.θ-o.θ) :
    -56/100 ≤ e ∧ e ≤ 61/100 ∧ e ≤ 84/100*o.b ∧
    171/100*q.a+83/100*o.b ≤ e+13/10 := by
  obtain ⟨h₁,h₂⟩ := h.shift
  have hlo := h.site.low
  have hhi := h.site.high
  have h₀ := h.site.lower
  have hu := h.site.upper h.far
  have hl := mul_le_mul_of_nonneg_left h.left rate_pos.le
  have hh := mul_le_mul_of_nonneg_left h.regular.X rate_pos.le
  have hd := mul_le_mul_of_nonneg_right rate_bounds.1 (by linarith only [h.left] : 0 ≤ q.a)
  have hw : 83/100*o.b ≤ tick 49152*o.b ∧ tick 49152*o.b ≤ 84/100*o.b := by
    have hy : 0 ≤ o.b := by linarith only [h.site.y]
    constructor
    · apply mul_le_mul_of_nonneg_right _ hy
      norm_num [tick,turnUnit]; linarith only [pi_gt_d20]
    · apply mul_le_mul_of_nonneg_right _ hy
      norm_num [tick,turnUnit]; linarith only [pi_lt_d20]
  norm_num [rate,tick,turnUnit] at h₁ h₂ hlo hhi h₀ hu hl hh hd hw
  repeat' apply And.intro
  all_goals linarith only [he,h₁,h₂,hlo,hhi,h₀,hu,hl,hh,hd,hw.1,hw.2,pi_lt_d20,pi_gt_d20]

private theorem trig (he : -56/100 ≤ e) (he' : e ≤ 61/100) :
    4/5 ≤ cos e ∧ |sin e| ≤ 61/100 ∧ e-4/100 ≤ sin e ∧ sin e ≤ e+4/100 := by
  have he₀ : |e| ≤ 61/100 := abs_le.mpr ⟨by linarith only [he],he'⟩
  have hs := pow_le_pow_left₀ (abs_nonneg _) he₀ 2
  rw [sq_abs] at hs
  refine ⟨by linarith only [hs,one_sub_sq_div_two_le_cos (x:=e)],
    abs_sin_le_abs.trans he₀,?_⟩
  rcases le_total 0 e with hp|hp
  · have h := mul_le_mul_of_nonneg_right hs hp
    constructor <;> linarith only [h,sin_ge_sub_cube hp,sin_le hp,he']
  · have hn : 0 ≤ -e := by linarith only [hp]
    have h := mul_le_mul_of_nonneg_right hs hn
    have ht := sin_ge_sub_cube hn
    have hl := sin_le hn
    rw [sin_neg] at ht hl
    constructor <;> linarith only [h,ht,hl,he]

theorem radial (h : NearEnd o q z) (he : e=q.θ-o.θ)
    (hd : ∀ p, o.inside p → ¬q.inside p) :
    (1+cos e+|sin e|)/2 ≤ o.a-cos e*q.a+sin e*q.b ∨
    (1+cos e+|sin e|)/2 ≤ cos e*o.a+sin e*o.b-q.a := by
  obtain ⟨he₁,he₂,ha,hb⟩ := h.control he
  obtain ⟨hc,hs,hl,hu⟩ := trig he₁ he₂
  have hc' : 0 ≤ cos e := by linarith only [hc]
  have h₀ : 1 ≤ cos e+|sin e| := by
    have hh := tax_min e
    rwa [abs_of_nonneg hc'] at hh
  have hxy : 6/10 ≤ q.a+q.b := by
    rcases h.regular.sum with hh|⟨hh,hk⟩
    · linarith only [hh]
    · linarith only [hh,hk]
  have aux {x d : ℝ} (hx : x ≤ d) (hx' : 0 ≤ x) :
      -(d*|sin e|) ≤ sin e*x ∧ sin e*x ≤ d*|sin e| := by
    apply abs_le.mp
    rw [abs_mul,abs_of_nonneg hx',mul_comm]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have bound {x d : ℝ} (hx : x ≤ d) (hl : 0 ≤ x) : cos e*x ≤ d :=
    le_trans (mul_le_of_le_one_left hl (cos_le_one e)) hx
  have qx := aux h.regular.X (by linarith only [h.left])
  have qy := aux h.regular.Y (by linarith only [h.regular.y])
  have oy := aux h.site.Y (by linarith only [h.site.y])
  have ax := bound h.regular.X (by linarith only [h.left])
  have ay := bound h.regular.Y (by linarith only [h.regular.y])
  have bx : 4/5*(13/10) ≤ cos e*o.a :=
    mul_le_mul hc h.site.x (by norm_num) hc'
  have by₀ : 4/5*o.b ≤ cos e*o.b :=
    mul_le_mul_of_nonneg_right hc (by linarith only [h.site.y])
  have by₁ : cos e*o.b ≤ o.b := bound le_rfl (by linarith only [h.site.y])
  have oq := Three.sat hd
  dsimp only at oq
  rw [←he,abs_of_nonneg hc'] at oq
  rcases oq with a|a|a|a
  · left
    rcases le_abs.mp a with h'|h'
    all_goals linarith only [h',h₀,ax,qy.1,hs,h.site.x]
  · rcases le_abs.mp a with h'|h'
    · linarith only [h',h₀,qx.2,hs,ay,h.site.y]
    · have hq := mul_nonneg hc' (by linarith only [h.regular.y] : 0 ≤ q.b)
      linarith only [h',qx.1,hs,hq,h.site.Y,hc]
  · right
    rcases le_abs.mp a with h'|h'
    all_goals linarith only [h',bx,oy.1,hs,h.regular.X,h₀]
  · rcases le_total 0 (sin e) with hp|hp
    · have hx := mul_le_mul_of_nonneg_left h.site.X hp
      have hy := mul_nonneg hp (show 0 ≤ o.a by linarith only [h.site.x])
      rcases le_abs.mp a with h'|h'
      · linarith only [h',hx,by₀,hu,ha,hc,h.regular.Y,h.site.Y,le_abs_self (sin e)]
      · linarith only [h',by₁,h.site.Y,h.regular.y,h₀,hy]
    · have hx := mul_le_mul_of_nonpos_left h.site.X hp
      have hy := mul_nonpos_of_nonpos_of_nonneg hp (show 0 ≤ o.a by linarith only [h.site.x])
      rcases le_abs.mp a with h'|h'
      · linarith only [h',by₀,h.site.y,h.regular.Y,h₀,hy]
      · linarith only [h',hx,by₁,hl,hb,hxy,h.left,hc,h.site.Y,neg_le_abs (sin e)]

end NearEnd
end
end ElevenPilot.Pressure.Rim
