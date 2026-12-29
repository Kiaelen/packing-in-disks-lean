module
public import RimAxes
@[expose] public section

/-!
## A heading bound for the third inner anchor

The large outer-center case only uses the tilted interval for the fourth slot.
For the complementary short radial case, separation of the centers gives a
stronger angular gap without any assumption about their supporting sides.
-/
namespace ElevenPilot.Clearing
open Real Twelve Pressure Pressure.Rim ElevenOuter
noncomputable section
set_option maxHeartbeats 2000000

variable {u o : Square} {z : ℝ}

private theorem polar {x y : ℝ} (hp : 0 < x) :
    ∃ d : ℝ, 0 < d ∧ d*cos (beta x y) = x ∧ d*sin (beta x y) = y ∧ d^2 = x^2+y^2 := by
  let d := x/cos (beta x y)
  have hc : 0 < cos (beta x y) := cos_arctan_pos _
  have hd : 0 < d := div_pos hp hc
  have hx : d*cos (beta x y) = x := div_mul_cancel₀ _ hc.ne'
  have hy : d*sin (beta x y) = y := by
    rw [show d*sin (beta x y) = x*tan (beta x y) by
      rw [tan_eq_sin_div_cos]; unfold d; ring,beta,tan_arctan,mul_div_cancel₀ _ hp.ne']
  refine ⟨d,hd,hx,hy,?_⟩
  linear_combination (d*cos (beta x y)+x)*hx + (d*sin (beta x y)+y)*hy -
    d^2*sin_sq_add_cos_sq (beta x y)

private theorem projected (o : Square) {d : ℝ}
    (hx : d*cos (beta o.a o.b)=o.a) (hy : d*sin (beta o.a o.b)=o.b) (a : ℝ) :
    Sep.depth o a ≤ d*cos (a-direction o) := by
  rw [direction,←sub_sub,cos_sub,Sep.depth]
  linarith only [congrArg (fun v => cos (a-o.θ)*v) hx,
    congrArg (fun v => sin (a-o.θ)*v) hy,Sep.tax_min (a-o.θ)]

private theorem small_gap (h : Link o u 0) (hu : InnerBounds u)
    (hn : Normalized o) (ho : ¬Inner o)
    (hx : o.a ≤ 1) (hy : -46/100 ≤ o.b) (hy' : o.b ≤ 0) :
    8/100 < direction u-direction o := by
  obtain ⟨d,hd,he,hf,hg⟩ := radial_center hn.folded (le_of_not_gt ho)
  obtain ⟨r,hr,hi,hj,hk⟩ := polar (x:=u.a) (y:=u.b) (by linarith only [hu.low])
  have d' : d ≤ 111/100 := by nlinarith only [hg,hx,hn.large,hy,hy']
  have r' : 34/100 ≤ r := by
    linarith only [hu.low,hi,mul_le_mul_of_nonneg_left (cos_le_one (beta u.a u.b)) hr.le]
  have r'' : r ≤ 8/10 := by
    have m := hu.norm
    unfold d2 at m
    nlinarith only [hk,m]
  have ordered := h.ordered
  norm_num [tick] at ordered
  obtain ⟨a,ha⟩ := Sep.normal_depth h.sep
  have h₁ := projected o he hf (a+π)
  rw [show a+π-direction o = a-direction o+π by ring,cos_add_pi] at h₁
  have h₂ := projected u hi hj a
  by_contra! hle
  have h₃ := (abs_le.mp (abs_cos_sub_cos_le (a-direction u) (a-direction o))).2
  rw [abs_of_nonpos (by linarith only [ordered])] at h₃
  have h₄ := mul_le_mul_of_nonneg_left
    (show cos (a-direction u)-cos (a-direction o) ≤ 8/100 by linarith only [h₃,hle]) hr.le
  have h₅ := mul_le_mul_of_nonneg_left (neg_one_le_cos (a-direction o))
    (sub_nonneg.mpr (r''.trans (by linarith only [hd] : (8/10:ℝ) ≤ d)))
  linarith only [ha,h₁,h₂,h₄,h₅,r',r'',d']

private theorem positive_beta (hn : Normalized o) (ho : ¬Inner o)
    (hx : 88/100 ≤ o.a) (hy : 0 ≤ o.b) : o.b/2 ≤ beta o.a o.b := by
  obtain ⟨d,hd,_,h,e⟩ := radial_center hn.folded (le_of_not_gt ho)
  have d' : d ≤ 2 := by
    have hw := hn.wall
    rw [abs_of_nonneg hy] at hw
    nlinarith only [hw,e,hx,hy]
  have p : 0 ≤ beta o.a o.b := arctan_nonneg.mpr (div_nonneg hy hn.large.le)
  linarith only [h,mul_le_mul_of_nonneg_right d' p,
    mul_le_mul_of_nonneg_left (sin_le p) (show 0 ≤ d by linarith only [hd])]

private theorem negative_beta (hn : Normalized o) (hy : o.b ≤ 0) :
    o.b/o.a ≤ beta o.a o.b := by
  have h := le_tan (arctan_nonneg.mpr
    (div_nonneg (neg_nonneg.mpr hy) hn.large.le)) (arctan_lt_pi_div_two _)
  rw [tan_arctan,neg_div,arctan_neg] at h
  exact neg_le_neg_iff.mp h

theorem heading (hu : InnerBounds u) (h : Link o u 0)
    (hn : Normalized o) (ho : ¬Inner o) (hf : Track.Four o z)
    (he : direction u-z ≤ tick 18432) :
    tick (-86016) ≤ u.θ-z ∧ u.θ-z ≤ tick 64512 := by
  have hp : 0 < u.a := by linarith only [hu.low]
  have h₁ : -1 ≤ u.b/u.a := by rw [le_div_iff₀ hp]; linarith only [(abs_le.mp hu.folded).1]
  have h₂ : u.b/u.a ≤ 1 := (div_le_one hp).mpr (le_trans (le_abs_self _) hu.folded)
  have hβ : -(π/4) ≤ beta u.a u.b ∧ beta u.a u.b ≤ π/4 := by
    rw [beta,←arctan_one,←arctan_neg]
    exact ⟨arctan_mono h₁,arctan_mono h₂⟩
  norm_num [tick,turnUnit,direction] at he ⊢
  refine ⟨?_,by linarith only [he,hβ.1]⟩
  have y := hf.y
  have Y := hf.Y
  have x := hf.x
  have l := hf.lower
  have a := h.ordered
  norm_num [Track.fence,tick,turnUnit,direction] at y Y x l a
  have g : 75/100 ≤ 43*π/180 := by linarith only [pi_gt_d20]
  have f : 43*π/180 ≤ 751/1000 := by linarith only [pi_lt_d20]
  rcases le_total 0 o.b with r | r
  · linarith only [a,l,positive_beta hn ho (by linarith only [x]) r,
      mul_le_mul_of_nonneg_right f r,Y,hβ.2,pi_gt_d20]
  have b := negative_beta hn r
  have c := mul_le_mul_of_nonpos_right g r
  rcases le_total 1 o.a with v|v
  · have e : o.b ≤ o.b/o.a := by
      rw [le_div_iff₀ hn.large]
      linarith only [mul_le_mul_of_nonpos_left v r]
    linarith only [a,l,b,c,e,y,hβ.2,pi_gt_d20]
  · have e : 114/100*o.b ≤ o.b/o.a := by
      rw [le_div_iff₀ hn.large]
      linarith only [mul_le_mul_of_nonpos_left x r,r]
    have d := small_gap h hu hn ho v (by linarith only [y]) r
    unfold direction at d
    linarith only [d,l,b,c,e,y,hβ.2,pi_gt_d20]

end
end ElevenPilot.Clearing
