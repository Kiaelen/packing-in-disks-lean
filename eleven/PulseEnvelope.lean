module
public import PulseSlab
@[expose] public section

/-!
## Eliminating the two possible separating directions

A determinant controls which side of the anchor's center ray
contains the pivot. Consequently the same projection bound holds
for either surviving separating direction.
-/
namespace ElevenPilot.Badge.Pulse
open Real Twelve Pressure
noncomputable section
set_option maxHeartbeats 2200000

def width (P ρ v : ℝ) := (P-H v)*(cos v+ρ*sin v)-1/2
def cost (P ρ z d : ℝ) :=
  (cos (z-d)+sin (z-d))/2-(P-H d)*(cos z+ρ*sin z)

variable {X Y p r v P ρ z w : ℝ}

theorem small_sin {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 71/100) : 0 ≤ sin t :=
  sin_nonneg_of_nonneg_of_le_pi ht (by linarith only [hu,pi_gt_d20])

theorem small_cos {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 71/100) : 74/100 ≤ cos t := by
  linarith only [one_sub_sq_div_two_le_cos (x:=t),pow_le_pow_left₀ ht hu 2]

theorem radial_positive (hr : -(1/5) ≤ ρ) (hz : 0 ≤ z) (hu : z ≤ 71/100) :
    0 ≤ cos z+ρ*sin z := by
  linarith only [small_cos hz hu,mul_le_mul_of_nonneg_right hr (small_sin hz hu),sin_le_one z]

theorem fee_mono (hx : 1/2 ≤ X) (hy : -(1/5) ≤ Y)
    (hz : 0 ≤ z) (hw : z ≤ w) (hu : w ≤ π/4) : fee X Y z ≤ fee X Y w := by
  have hs := sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hz,pi_pos])
    (by linarith only [hu,pi_pos]) hw
  have hc := cos_le_cos_of_nonneg_of_le_pi hz (by linarith only [hu,pi_pos]) hw
  unfold fee
  linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ Y+1/2 by linarith only [hy]),
    mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hx)]

theorem sum_mono (hz : 0 ≤ z) (hw : z ≤ w) (hu : w ≤ π/4) :
    cos z+sin z ≤ cos w+sin w := by
  have h := cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr hu)
    (by linarith only [hz,pi_pos]) (show π/4-w ≤ π/4-z by linarith only [hw])
  rw [cos_sub,cos_sub,cos_pi_div_four,sin_pi_div_four] at h
  apply le_of_mul_le_mul_left _ (show 0 < √2 by positivity)
  linarith only [h]

theorem H_small (v : ℝ) : H v ≤ 3/2 := by
  unfold H
  linarith only [cos_le_one v,abs_sin_le_one v]

namespace Near

theorem pos_radial (h : Near X Y p r v P ρ) (hv : 0 ≤ v) : D p r v ≤ P := by
  rcases h.slab.reach with hv'|hv'
  · unfold D
    have hs := small_sin hv (by linarith only [h.hi'])
    linarith only [mul_nonpos_of_nonpos_of_nonneg hv' hs,h.slab.radius,
      mul_le_mul_of_nonneg_left (cos_le_one v) (show 0 ≤ p by linarith only [h.slab.pl])]
  have hu : (D p r v)^2+(J p r v)^2=p^2+r^2 := by
    unfold D J
    linear_combination (p^2+r^2)*sin_sq_add_cos_sq v
  nlinarith only [hu,sq_nonneg (J p r v),hv',h.slab.pl,h.slab.radius]

theorem neg_radial (h : Near X Y p r v P ρ) (hv : v ≤ 0) :
    D p r v ≤ P*H v := by
  have hh := H_one (show 0 ≤ cos v by linarith only [h.cosine])
  have hs := sin_nonpos_of_nonpos_of_neg_pi_le hv (by linarith only [h.lo,pi_gt_d20])
  have hc := sub_nonneg.mpr (cos_le_one v)
  have hp := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr h.slab.radius)
  have hk := mul_nonneg (sub_nonneg.mpr hh)
    (show 0 ≤ p-151/100 by linarith only [h.slab.pl])
  unfold D H at *
  rw [abs_of_nonpos hs] at *
  linarith only [hp,hk,hh,hs,hc,h.slab.radius,mul_le_mul_of_nonpos_right h.slab.rl hs,
    mul_le_mul_of_nonneg_right h.slab.pl hc]

theorem project (h : Near X Y p r v P ρ) {K : ℝ}
    (hz : 0 ≤ z) (hu : z ≤ 71/100) (hw : 0 ≤ z-v) (hw' : z-v ≤ π/4)
    (hk : K ≤ H v) (hd : K*D p r v ≤ P*H v) :
    X*cos (z-v)-Y*sin (z-v) ≤ (P-K)*(cos z+ρ*sin z) := by
  have hr := radial_positive h.slab.min hz hu
  have hx : 0 ≤ X := by linarith only [h.x]
  have hp : 0 < p := by linarith only [h.slab.pl]
  have hs := small_sin hz hu
  have ht := mul_le_mul_of_nonneg_right h.slab.slope hs
  rcases h.horizontal with hm|hm
  · have h₁ : X*p ≤ (P-K)*D p r v := by
      linarith only [hd,mul_le_mul_of_nonneg_left hm (show 0 ≤ P by
        linarith only [h.slab.pl,h.slab.radius]),mul_le_mul_of_nonneg_left h.slab.radius hx]
    have h₂ := mul_le_mul_of_nonneg_right h.ordered'
      (sin_nonneg_of_nonneg_of_le_pi hw (by linarith only [hw',pi_pos]))
    have h₃ : D p r v*cos (z-v)-J p r v*sin (z-v) = p*cos z+r*sin z := by
      rw [cos_sub,sin_sub]
      unfold D J
      linear_combination (p*cos z+r*sin z)*sin_sq_add_cos_sq v
    apply le_of_mul_le_mul_left _ (show 0 < D p r v by linarith only [h.forward.1])
    linarith only [h₂,congrArg (X*·) h₃,mul_le_mul_of_nonneg_left ht hx,
      mul_le_mul_of_nonneg_right h₁ hr]
  · have h₁ : J X Y v ≤ ρ*D X Y v := by
      apply le_of_mul_le_mul_left _ hp
      linarith only [h.across,mul_le_mul_of_nonneg_right h.slab.slope h.anchor.1.1]
    have h₂ : X*cos (z-v)-Y*sin (z-v) = D X Y v*cos z+J X Y v*sin z := by
      rw [cos_sub,sin_sub]
      unfold D J
      ring
    have h₃ : D X Y v ≤ P-K := by linarith only [h.slab.radius,hm,hk]
    linarith only [h₂,mul_le_mul_of_nonneg_right h₁ hs,mul_le_mul_of_nonneg_right h₃ hr]

theorem positive_fee (h : Near X Y p r v P ρ) (hv : 0 ≤ v)
    (hz : 0 ≤ z) (hu : z ≤ 71/100) (hw : 0 ≤ z-v) (hw' : z-v ≤ π/4) :
    cost P ρ z v ≤ fee X Y (z-v) := by
  have hh : 0 ≤ H v := by linarith only [H_one (show 0 ≤ cos v by linarith only [h.cosine])]
  have a := h.project hz hu hw hw' le_rfl
    (by rw [mul_comm];exact mul_le_mul_of_nonneg_right (h.pos_radial hv) hh)
  unfold cost fee
  linarith only [a]

theorem negative_fee (h : Near X Y p r v P ρ) (hv : v ≤ 0)
    (hz : 0 ≤ z) (hu : z ≤ 71/100) (hw' : z-v ≤ π/4) :
    cost P ρ z 0 ≤ fee X Y (z-v) := by
  have hh := H_one (show 0 ≤ cos v by linarith only [h.cosine])
  have a := h.project hz hu (by linarith only [hz,hv]) hw' hh
    (by rw [one_mul];exact h.neg_radial hv)
  unfold cost fee
  rw [sub_zero,show H 0 = 1 by norm_num [H]]
  linarith only [a,sum_mono hz (show z ≤ z-v by linarith only [hv]) hw']

theorem positive_width (h : Near X Y p r v P ρ) (hv : 0 ≤ v) :
    X-1/2 ≤ width P ρ v := by
  have a := h.positive_fee hv hv (by linarith only [h.hi']) (by linarith)
    (by linarith only [pi_pos])
  unfold width
  simp only [cost,fee,sub_self,sin_zero,cos_zero] at a
  linarith only [a]

theorem negative_width (h : Near X Y p r v P ρ) (hv : v ≤ 0) (hv' : -(2/5) ≤ v) :
    X-1/2 ≤ P-3/2 := by
  have hs := sin_nonpos_of_nonpos_of_neg_pi_le hv (by linarith only [h.lo,pi_gt_d20])
  have hc := sub_nonneg.mpr (cos_le_one v)
  have hd : 1-cos v ≤ -(1/4)*sin v := by
    have hu := quarter_sin (neg_nonneg.mpr hv) (by linarith only [hv',pi_gt_d20])
    rw [sin_neg] at hu
    linarith only [hu,one_sub_sq_div_two_le_cos (x:=v),hv,
      mul_le_mul_of_nonpos_right hv' hv]
  rcases h.horizontal with hm|hm
  · unfold D H at hm
    rw [abs_of_nonpos hs] at hm
    linarith only [hm,h.slab.radius,hs,hc,mul_le_mul_of_nonpos_right h.slab.rl hs,
      mul_le_mul_of_nonneg_right h.slab.pl hc]
  · unfold D H at hm
    rw [abs_of_nonpos hs] at hm
    linarith only [hm,h.slab.radius,hs,mul_le_mul_of_nonneg_left hd
      (show 0 ≤ X+1/2 by linarith only [h.x]),mul_le_mul_of_nonpos_right h.top hs,
      mul_le_mul_of_nonpos_right h.x.le hs]

end Near
end
end ElevenPilot.Badge.Pulse
