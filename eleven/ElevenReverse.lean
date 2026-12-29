module
public import ElevenNormals
public import ElevenTaxicab
@[expose] public section

/-!
## Clockwise turns between the two supporting lines

A turn may be negative when the strip is wider than one. Write δ
for the magnitude of a clockwise turn and z for the larger inward
offset beyond one half. The radial projection loss is at least
cos(B−δ)−cos B where B=arccos(−z). The square also loses the minimum
sum of its two widths when rotated between those normals.
-/
namespace ElevenPilot
open Real ElevenOuter
noncomputable section

private theorem fold_width (a g e : ℝ) (h : a+g=π+e) :
    1+cos e+sin e ≤ (|cos a|+|sin a|)+(|cos g|+|sin g|) := by
  have hw := taxi_min3 1 1 0 a (-g) a 0 (by norm_num) (by norm_num) le_rfl
  rw [show -g-a=-(π+e) by linarith only [h],
    show a- -g=π+e by linarith only [h]] at hw
  rw [add_comm π e] at hw
  simp only [taxi,cos_neg,sin_neg,abs_neg,cos_add_pi,sin_add_pi,
    sub_zero,one_mul,zero_mul,add_zero,sub_self,cos_zero,sin_zero,abs_zero,abs_one] at hw
  rw [show |cos e|+|sin e|+1=1+(|cos e|+|sin e|) by ring] at hw
  simp only [min_self] at hw
  linarith only [hw,le_abs_self (cos e),le_abs_self (sin e)]

private theorem bound_B {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 657/1000) :
    arccos (-z) ≤ π-π/4 := by
  by_contra! he
  have h := cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) (arccos_le_pi _) he
  rw [cos_arccos (by linarith) (by linarith),cos_pi_sub,cos_pi_div_four] at h
  nlinarith only [hz',h,sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sqrt_nonneg (2:ℝ)]

private theorem offset {z d a : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 657/1000)
    (hd : 1 ≤ d) (ha : |a| ≤ π) (hh : -z ≤ d*cos a) :
    a ≤ arccos (-z) := by
  by_contra! he
  have h := cos_lt_cos_of_nonneg_of_le_pi (arccos_nonneg _) (le_trans (le_abs_self _) ha) he
  rw [cos_arccos (by linarith) (by linarith)] at h
  linarith only [hh,h,mul_le_mul_of_nonpos_right hd (show cos a ≤ 0 by linarith)]

private theorem loss {a g B e : ℝ} (he : 0 ≤ e) (hb : B ≤ π)
    (ha : a ≤ B) (hg : g ≤ B) (h : a+g=π+e) (h' : g ≤ a) :
    cos a+cos g ≤ cos B-cos (B-e) := by
  have hs (x : ℝ) : cos x-cos (x-e) = -2*sin (x-e/2)*sin (e/2) := by
    rw [cos_sub_cos,show (x+(x-e))/2=x-e/2 by ring,show (x-(x-e))/2=e/2 by ring]
  have hc := cos_le_cos_of_nonneg_of_le_pi
    (show 0 ≤ a-e/2-π/2 by linarith only [h,h'])
    (show B-e/2-π/2 ≤ π by linarith only [hb,he,pi_pos]) (by linarith only [ha])
  rw [cos_sub_pi_div_two,cos_sub_pi_div_two] at hc
  have hp := sin_nonneg_of_nonneg_of_le_pi
    (show 0 ≤ e/2 by linarith only [he]) (by linarith only [h,ha,hg,hb,pi_pos])
  rw [show g=π-(a-e) by linarith only [h],cos_pi_sub]
  linarith only [hs a,hs B,mul_le_mul_of_nonneg_right hc hp]

theorem reverse_loss {x y t w a g e z : ℝ}
    (hxy : |y| ≤ x) (hn : 1 ≤ x^2+y^2)
    (ha : |a-beta x y| ≤ π) (hg : |g+beta x y| ≤ π)
    (ht : t ≤ support x y a) (hw : w ≤ support x (-y) g)
    (hz : 0 ≤ z) (hz' : z ≤ 657/1000)
    (hzt : -z ≤ t+1/2) (hzw : -z ≤ w+1/2)
    (he : 0 ≤ e) (h : a+g=π+e) :
    e ≤ 2*arccos (-z)-π ∧
    cos (arccos (-z)-e)-cos (arccos (-z))+(1+cos e+sin e)/2 ≤ -t-w := by
  obtain ⟨d,hd,hx,hy,_⟩ := radial_center hxy hn
  have h₁ : d*cos (a-beta x y)=x*cos a+y*sin a := by
    rw [cos_sub]
    linear_combination cos a * hx + sin a * hy
  have h₂ : d*cos (g+beta x y)=x*cos g+(-y)*sin g := by
    rw [cos_add]
    linear_combination cos g * hx - sin g * hy
  rw [support] at ht hw
  have hl := offset hz hz' hd ha (by linarith only [h₁,hzt,ht,tax_min a])
  have hr := offset hz hz' hd hg (by linarith only [h₂,hzw,hw,tax_min g])
  have hb := bound_B hz hz'
  have hmax : e ≤ 2*arccos (-z)-π := by linarith only [h,hl,hr]
  refine ⟨hmax,?_⟩
  have hc : cos (a-beta x y)+cos (g+beta x y) ≤ cos (arccos (-z))-cos (arccos (-z)-e) := by
    rcases le_total (g+beta x y) (a-beta x y) with hle|hle
    · exact loss he (arccos_le_pi _) hl hr (by linarith only [h]) hle
    · rw [add_comm]
      exact loss he (arccos_le_pi _) hr hl (by linarith only [h]) hle
  have hle := cos_le_cos_of_nonneg_of_le_pi
    (show 0 ≤ arccos (-z)-e by linarith only [hb,hmax,pi_pos])
    (arccos_le_pi _) (by linarith only [he])
  have hmul := mul_le_mul_of_nonpos_right hd (le_trans hc (sub_nonpos.mpr hle))
  linarith only [ht,hw,h₁,h₂,hmul,hc,fold_width _ _ _ h]

private theorem loss_mono {u e B : ℝ} (hu : 0 ≤ u) (he : u ≤ e)
    (hb : B ≤ π-π/4) (hm : e ≤ 2*B-π) :
    cos (B-u)-cos B+(1+cos u+sin u)/2 ≤ cos (B-e)-cos B+(1+cos e+sin e)/2 := by
  let v := (u+e)/2
  let d := (e-u)/2
  have hv : 0 ≤ v := by unfold v; linarith only [hu,he]
  have hd := sin_nonneg_of_nonneg_of_le_pi
    (show 0 ≤ d by unfold d; linarith only [he]) (by unfold d; linarith only [hu,hm,hb,pi_pos])
  have hs : 1/2 ≤ sin (B-v) := by
    have ha : |B-v-π/2| ≤ π/3 := by
      have hz : v ≤ e := by unfold v; linarith only [he]
      exact abs_le.mpr ⟨by linarith only [hz,hm,hb,pi_pos],by linarith only [hv,hb,pi_pos]⟩
    have hc := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) ha
    rwa [cos_pi_div_three,cos_abs,cos_sub_pi_div_two] at hc
  have ha : cos (B-e)-cos (B-u)=2*sin (B-v)*sin d := by
    rw [cos_sub_cos,show (B-e+(B-u))/2=B-v by unfold v; ring,
      show (B-e-(B-u))/2= -d by unfold d; ring,sin_neg]
    ring
  have hc : cos e-cos u= -2*sin v*sin d := by
    rw [cos_sub_cos,show (e+u)/2=v by unfold v; ring]
  have hn := strictMonoOn_sin.monotoneOn
    (show u ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith [pi_pos],by linarith only [hm,hb,he]⟩)
    ⟨by linarith [pi_pos], by linarith only [hm,hb]⟩ he
  linarith only [ha,hc,hn,mul_le_mul_of_nonneg_right hs hd,mul_le_of_le_one_left hd (sin_le_one v)]

theorem reverse_turn {x y t w a g u z : ℝ}
    (hxy : |y| ≤ x) (hn : 1 ≤ x^2+y^2)
    (ha : |a-beta x y| ≤ π) (hg : |g+beta x y| ≤ π)
    (ht : t ≤ support x y a) (hw : w ≤ support x (-y) g)
    (hz : 0 ≤ z) (hz' : z ≤ 657/1000)
    (hzt : -z ≤ t+1/2) (hzw : -z ≤ w+1/2)
    (hu : 0 ≤ u)
    (cost : -t-w < z*(1-cos u) + √(1-z^2)*sin u+(1+cos u+sin u)/2) :
    -u < π-a-g := by
  by_contra! h
  obtain ⟨hm,hc⟩ := reverse_loss hxy hn ha hg ht hw hz hz' hzt hzw
    (show 0 ≤ a+g-π by linarith only [h,hu]) (by ring)
  have hc' := (loss_mono hu (by linarith only [h]) (bound_B hz hz') hm).trans hc
  rw [cos_sub,cos_arccos (by linarith) (by linarith),sin_arccos,neg_sq] at hc'
  linarith only [hc',cost]

end
end ElevenPilot
