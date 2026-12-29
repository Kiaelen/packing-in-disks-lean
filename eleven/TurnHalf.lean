module
public import TurnSingle
public import TurnCover
@[expose] public section

/-!
# Half-angle estimates for the short band

The tangent of the half-angle puts both the separating-axis charge
and the angular cost at a diagonal inner corner on a common rational
interval. Only the upper bound for the angle itself uses a polynomial.
-/
namespace ElevenPilot.Short
open Real Twelve Pressure
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem low_rate : (1711:ℝ)/1000 ≤ tick 100400 := by
  norm_num [tick,turnUnit]
  linarith only [pi_gt_d4]

theorem high_rate : tick 100400 ≤ (1712:ℝ)/1000 := by
  norm_num [tick,turnUnit]
  linarith only [pi_lt_d4]

private theorem atan_upper (r : ℝ) (hr : 0 ≤ r) :
    arctan r ≤ r-r^3/3+r^5/5 := by
  let f (x : ℝ) := x-x^3/3+x^5/5-arctan x
  have hd (x : ℝ) : ∃ v : ℝ, HasDerivAt f v x ∧ 0 ≤ v := by
    have h := hasDerivAt_id' x
    have p := (h.sub ((h.pow 3).div_const 3)).add ((h.pow 5).div_const 5)
    refine ⟨_,p.sub (Real.hasDerivAt_arctan x),?_⟩
    norm_num
    have h₁ : 0 < 1+x^2 := by positivity
    field_simp
    nlinarith only [show 0 ≤ x^6 by positivity]
  have hm : MonotoneOn f (Set.Icc 0 r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · intro x _
      obtain ⟨_,hx,_⟩ := hd x
      exact hx.continuousAt.continuousWithinAt
    · intro x _
      obtain ⟨_,hx,_⟩ := hd x
      exact hx.differentiableAt.differentiableWithinAt
    · intro x _
      obtain ⟨_,hx,hu⟩ := hd x
      rwa [hx.deriv]
  have h := hm (show 0 ∈ Set.Icc (0:ℝ) r from ⟨le_rfl,hr⟩) ⟨hr,le_rfl⟩ hr
  simp [f] at h
  linarith

theorem half_parameter {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ π/4) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 42/100 ∧
      sin t=2*r/(1+r^2) ∧ cos t=(1-r^2)/(1+r^2) ∧
      t ≤ 2*r*(1-29/100*r^2) := by
  let x := t/2
  have hx : x ∈ Set.Ioo (-(π/2)) (π/2) := by
    constructor <;> unfold x <;> linarith only [ht,hu,pi_pos]
  have hc := cos_pos_of_mem_Ioo hx
  have hq := sin_sq_add_cos_sq x
  let r := tan x
  have hr : 0 ≤ r := by
    rw [show r=sin x/cos x by simp [r,tan_eq_sin_div_cos]]
    exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi (by unfold x; positivity)
      (by unfold x; linarith only [hu,pi_pos])) hc.le
  have hs : sin t=2*r/(1+r^2) := by
    rw [show t=2*x by unfold x; ring,sin_two_mul]
    dsimp [r]
    rw [tan_eq_sin_div_cos]
    field_simp
    linear_combination sin x * hq
  have hk : cos t=(1-r^2)/(1+r^2) := by
    rw [show t=2*x by unfold x; ring,cos_two_mul]
    dsimp [r]
    rw [tan_eq_sin_div_cos]
    field_simp
    linear_combination 2 * cos x ^ 2 * hq
  have h₁ : 701/1000 ≤ cos t := by
    apply le_trans _ (cos_le_cos_of_nonneg_of_le_pi ht (by linarith [pi_pos]) hu)
    rw [cos_pi_div_four]
    nlinarith only [Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num),sqrt_nonneg (2:ℝ)]
  have h₂ : r ≤ 42/100 := by
    rw [hk,le_div_iff₀ (by positivity)] at h₁
    nlinarith only [h₁,hr]
  refine ⟨r,hr,h₂,hs,hk,?_⟩
  have h₃ := atan_upper r hr
  rw [show arctan r=t/2 from arctan_tan hx.1 hx.2] at h₃
  have hh : 0 ≤ r^3 * ((42/100)^2-r^2) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_pow_left₀ hr h₂ 2))
  linarith only [h₃,hh,show 0 ≤ r^3 by positivity]

private theorem corner_poly (r : ℝ) (hl : 0 ≤ r) (hu : r ≤ 42/100) :
    1711/1000*(6271/10000 - 1157/1000*r) ≥
      (1-29/100*r^2)*(1-14/10*r-r^2) := by
  let x := r-267/1000
  have h₁ : -267/1000 ≤ x := by unfold x; linarith
  have h₂ : x ≤ 153/1000 := by unfold x; linarith
  have h₃ : x^2 ≤ 1/10 := by nlinarith only [h₁,h₂]
  have hq : 0 ≤ x^2*(84075114/10^8-71572/10^5*x-29/100*x^2) := by
    exact mul_nonneg (sq_nonneg x) (by linarith only [h₂,h₃])
  unfold x at hq h₁
  linarith only [hq,h₁]

theorem diagonal {X Y : ℝ} (hw : 7/10*X+Y ≥ 587/1000)
    (t : ℝ) (ht : 0 ≤ t) (hu : t < π/4)
    (hh : (X+1/2)*cos t+(Y+1/2)*sin t ≤ 1157/1000) :
    t ≤ tick 100400*((X+1/2)*cos t+(Y+1/2)*sin t-(X+1/2)) := by
  obtain ⟨r,hl,hr,hs,hc,hb⟩ := half_parameter ht hu.le
  have h₀ : 0 < 1-14/10*r-r^2 := by nlinarith only [hl,hr]
  have hd : 0 < cos t-7/10*sin t := by
    rw [hs,hc]
    field_simp
    linarith only [h₀]
  have h₁ : t*(cos t-7/10*sin t) ≤ 1711/1000 *
      (6271/10000*sin t-1157/1000*(1-cos t)) := by
    refine (mul_le_mul_of_nonneg_right hb hd.le).trans ?_
    rw [hs,hc]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left (corner_poly r hl hr) hl]
  have h₂ := mul_le_mul_of_nonneg_right hw (sin_nonneg_of_nonneg_of_le_pi ht
    (by linarith only [hu,pi_pos]))
  have h₃ := mul_le_mul_of_nonneg_right hh
    (show 0 ≤ 1-cos t+7/10*sin t from add_nonneg (sub_nonneg.mpr (cos_le_one t))
      (mul_nonneg (by norm_num) (sin_nonneg_of_nonneg_of_le_pi ht
        (by linarith only [hu,pi_pos]))))
  have h₄ : t ≤ 1711/1000*((X+1/2)*cos t+(Y+1/2)*sin t-(X+1/2)) := by
    apply (mul_le_mul_iff_left₀ hd).mp
    linarith only [h₁,h₂,h₃]
  exact h₄.trans (mul_le_mul_of_nonneg_right low_rate (by linarith only [h₄,ht]))

end
end ElevenPilot.Short
