module

public import ElevenArcTrig

@[expose] public section

/-!
# An analytic one-sided angular margin of 18.5 degrees

A tangent to the quadratic disk constraint bounds the radial variable
linearly. Adding a multiple of the unit-vector identity then leaves a
positive definite quadratic in the absolute direction cosines.
-/
namespace ElevenOuter
open Real
noncomputable section

/-- Complete both squares after adding 0.67 times the unit-circle
identity. The tangent to the radial quadratic is taken at 1.535. -/
private theorem ellipse (u v : ℝ) (huv : u^2+v^2=1) :
    ((1107/500)^2-1/2+(1535/1000)^2)*u <
      (1/2 + (1264/1000)*u - (423/1000)*v)*(2*(1535/1000)+u+v) := by
  have a := sq_nonneg (2*(1934:ℝ)*u+841*v-2377541/1000)
  have b := sq_nonneg ((4*(1934:ℝ)*247-841^2)*v-2*1934*(79861/100)+841*(2377541/1000))
  linarith only [a,b,huv]

private theorem radial (u v d : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u^2+v^2 = 1) (hd : 1 ≤ d)
    (hw : d^2 + d*(u+v) + 1/2 ≤ (1107/500)^2) :
    |r*cos sideAngle - d| * u + r*sin sideAngle*v < 1/2 := by
  have hs := mul_le_mul_of_nonneg_right side_sin.2 hv
  rcases le_total d (r*cos sideAngle) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have h₁ := mul_le_mul_of_nonneg_right (sub_le_sub side_cos.2 hd) hu
    have h₂ : (12642/10000-1)*u + 423/1000*v < 1/2 := by
      by_contra! hn
      have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hn 2
      linarith only [he,huv,sq_nonneg ((12642/10000-1)*v - 423/1000*u)]
    linarith only [hs,h₁,h₂]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have hh : d*(2*(1535/1000)+u+v) ≤ (1107/500)^2-1/2+(1535/1000)^2 :=
      by linarith only [hw,sq_nonneg (d-1535/1000)]
    have ht : d*u < 1/2 + 1264/1000*u - 423/1000*v := by
      apply (mul_lt_mul_iff_left₀ (show 0 < 2*(1535/1000)+u+v by linarith)).mp
      linarith only [mul_le_mul_of_nonneg_right hh hu,ellipse u v huv]
    linarith only [ht,hs,mul_le_mul_of_nonneg_right side_cos.1 hu]

theorem x_min {x y : ℝ} (hxy : |y| ≤ x) (hn : 1 ≤ x^2+y^2) : 7/10 ≤ x := by
  have hu := pow_le_pow_left₀ (abs_nonneg _) hxy 2
  rw [sq_abs] at hu
  nlinarith [abs_nonneg y]

theorem y_large {x y : ℝ} (hxy : |y| ≤ x) (hn : 1 ≤ x^2+y^2)
    (hx : x+1/2 ≤ r) : 1/2 < |y| := by
  unfold r at hx
  have hu := pow_le_pow_left₀ ((abs_nonneg _).trans hxy) (show x ≤ 833/1000 by linarith) 2
  nlinarith [abs_nonneg y,sq_abs y]

theorem beta_neg (x y : ℝ) : beta x (-y) = -beta x y := by
  rw [beta,neg_div,arctan_neg]; rfl

theorem beta_bounds {x y : ℝ} (hxy : |y| ≤ x) (hn : 1 ≤ x^2+y^2) :
    -(π/4) ≤ beta x y ∧ beta x y ≤ π/4 := by
  have hp : 0 < x := by linarith [x_min hxy hn]
  have h₁ : -1 ≤ y/x := by rw [le_div_iff₀ hp]; linarith [(abs_le.mp hxy).1]
  have h₂ : y/x ≤ 1 := (div_le_one hp).mpr (le_trans (le_abs_self _) hxy)
  rw [beta,←arctan_one,←arctan_neg]
  exact ⟨arctan_mono h₁,arctan_mono h₂⟩

theorem radial_center {x y : ℝ} (hxy : |y| ≤ x) (hn : 1 ≤ x^2+y^2) :
    ∃ d : ℝ, 1 ≤ d ∧ d*cos (beta x y) = x ∧ d*sin (beta x y) = y ∧ d^2 = x^2+y^2 := by
  have hp : 0 < x := by linarith [x_min hxy hn]
  let d := x/cos (beta x y)
  have hc : 0 < cos (beta x y) := cos_arctan_pos _
  have hd : 0 < d := div_pos hp hc
  have hx : d*cos (beta x y) = x := div_mul_cancel₀ _ hc.ne'
  have hy : d*sin (beta x y) = y := by
    rw [show d*sin (beta x y) = x*tan (beta x y) by
      rw [tan_eq_sin_div_cos]; unfold d; ring,beta,tan_arctan,mul_div_cancel₀ _ hp.ne']
  have he : d^2 = x^2+y^2 := by
    linear_combination (d*cos (beta x y)+x)*hx + (d*sin (beta x y)+y)*hy -
      d^2*sin_sq_add_cos_sq (beta x y)
  exact ⟨d,by nlinarith,hx,hy,he⟩

theorem side_interior {x y : ℝ} (hxy : |y| ≤ x) (hn : 1 ≤ x^2+y^2)
    (hw : (x+1/2)^2+(|y|+1/2)^2 ≤ (1107/500)^2) :
    |r*cos (beta x y+sideAngle)-x| < 1/2 ∧ |r*sin (beta x y+sideAngle)-y| < 1/2 := by
  obtain ⟨d,hd,hx,hy,he⟩ := radial_center hxy hn
  let b := beta x y
  have ha : d*|cos b|=x := by rw [abs_of_pos (show 0 < cos b from cos_arctan_pos _)]; exact hx
  have hb : d*|sin b|=|y| := by rw [←hy,abs_mul,abs_of_nonneg (by linarith : 0 ≤ d)]
  have hs : |cos b|^2+|sin b|^2=1 := by rw [sq_abs,sq_abs,add_comm,sin_sq_add_cos_sq]
  have h0 : d^2 + d*(|cos b|+|sin b|)+1/2 ≤ (1107/500)^2 := by
    linarith only [hw,he,ha,hb,sq_abs y]
  constructor
  · have h := radial _ _ _ (abs_nonneg _) (abs_nonneg _) hs hd h0
    have eq : r*cos (beta x y+sideAngle)-x =
        (r*cos sideAngle-d)*cos b - (r*sin sideAngle)*sin b := by
      rw [cos_add]
      unfold b
      linarith only [hx]
    rw [eq]
    refine (abs_sub _ _).trans_lt ?_
    rw [abs_mul,abs_mul,abs_of_nonneg side_sin.1]
    exact h
  · have h := radial |sin b| |cos b| d (abs_nonneg _) (abs_nonneg _)
      (by rwa [add_comm]) hd (by rwa [add_comm |sin b|])
    have eq : r*sin (beta x y+sideAngle)-y =
        (r*cos sideAngle-d)*sin b + (r*sin sideAngle)*cos b := by
      rw [sin_add]
      unfold b
      linarith only [hy]
    rw [eq]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul,abs_mul,abs_of_nonneg side_sin.1]
    exact h

theorem above_near {a t : ℝ} (ht : |t| < π/2) :
    |t| < arccos (a/r) ↔ a < r*cos t := by
  rw [arccos_eq_pi_div_two_sub_arcsin,lt_sub_comm,
    arcsin_lt_iff_lt_sin' (show π/2-|t| ∈ Set.Ioc (-(π/2)) (π/2) from
      ⟨by linarith [pi_pos],by linarith [abs_nonneg t]⟩),sin_pi_div_two_sub,
      cos_abs,div_lt_iff₀ r_pos,mul_comm]

theorem below_far {a t : ℝ} (ht : 0 < t) (ht' : t < π/2) :
    arccos (a/r) < t ↔ r*cos t < a := by
  rw [arccos_eq_pi_div_two_sub_arcsin,sub_lt_comm,
    lt_arcsin_iff_sin_lt' (show π/2-t ∈ Set.Ico (-(π/2)) (π/2) from
      ⟨by linarith [pi_pos],by linarith⟩),sin_pi_div_two_sub,
      lt_div_iff₀ r_pos,mul_comm]

theorem sin_upper {a t : ℝ} (ht : -(π/2) ≤ t) (ht' : t < π/2) :
    t < arcsin (a/r) ↔ r*sin t < a := by
  rw [lt_arcsin_iff_sin_lt' ⟨ht,ht'⟩,lt_div_iff₀ r_pos,mul_comm]

theorem one_sided {x y : ℝ} (hxy : |y| ≤ x) (hn : 1 ≤ x^2+y^2)
    (hw : (x+1/2)^2+(|y|+1/2)^2 ≤ (1107/500)^2) :
    37*π/360 ≤ hi x y - beta x y := by
  let t := beta x y + sideAngle
  have ht : |t| < π/2 := by
    obtain ⟨h₁,h₂⟩ := beta_bounds hxy hn
    unfold t sideAngle
    rw [abs_lt]
    constructor <;> linarith [pi_pos]
  obtain ⟨hx,hy⟩ := side_interior hxy hn hw
  change |r*cos t-x| < 1/2 at hx
  change |r*sin t-y| < 1/2 at hy
  have hs : t < hi x y := by
    rw [hi,lt_min_iff,lt_min_iff]
    refine ⟨(le_abs_self t).trans_lt ((above_near ht).mpr (by linarith [(abs_lt.mp hx).1])),
      (sin_upper (abs_lt.mp ht).1.le (abs_lt.mp ht).2).mpr (by linarith [(abs_lt.mp hy).2]),?_⟩
    split
    · next h =>
      have hh := y_large hxy hn h.2.le
      rw [abs_of_neg h.1] at hh
      have hneg : t < 0 := by
        by_contra! hpos
        have hp := mul_nonneg r_pos.le (sin_nonneg_of_nonneg_of_le_pi hpos
          (by linarith [(abs_lt.mp ht).2,pi_pos]))
        linarith only [hp,hh,(abs_lt.mp hy).2]
      rw [lt_neg,below_far (neg_pos.mpr hneg) (by linarith [(abs_lt.mp ht).1]),cos_neg]
      linarith [(abs_lt.mp hx).2]
    · exact (abs_lt.mp ht).2
  unfold t sideAngle at hs
  linarith only [hs]

end
end ElevenOuter
