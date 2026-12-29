module
public import ElevenTransfer
@[expose] public section

/-!
# A Lipschitz coordinate for support heights

Inside a sign chamber h is the projection of the active corner. Thus
h² + (h')² is the squared distance of that corner. The wall gives a
stronger inequality (h+1)² + (h')² ≤ R², including at a one-sided
transition between chambers. The transformed height arcsin((h+1)/R)
is consequently 1-Lipschitz in the normal angle.
-/
namespace ElevenPilot
open Real Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1200000

def phase (R h : ℝ) := arcsin ((h+1)/R)

private theorem right_sign (f : ℝ → ℝ) (a c : ℝ) (hf : ContinuousAt f a)
    (ht : ∀ u, f (a+u)=f a*cos u+c*sin u) :
    ∃ s : ℝ, |s|=1 ∧ ∀ᶠ t in 𝓝[≥] a, |f t|=s*f t := by
  rcases lt_trichotomy (f a) 0 with hl|he|hr
  · refine ⟨-1,by simp,?_⟩
    filter_upwards [(hf.continuousWithinAt (s:=Ici a)).eventually (gt_mem_nhds hl)] with t ht
    rw [abs_of_neg (show f t<0 from ht),neg_one_mul]
  · obtain ⟨s,hs,hc⟩ : ∃ s : ℝ, |s|=1 ∧ 0 ≤ s*c := by
      rcases le_total 0 c with h|h
      · exact ⟨1,abs_one,by simpa⟩
      · exact ⟨-1,by simp,by simpa⟩
    refine ⟨s,hs,?_⟩
    filter_upwards [Ico_mem_nhdsGE (show a<a+π by linarith [pi_pos])] with t h
    have hu := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr h.1) (by linarith only [h.2])
    have hh := ht (t-a)
    rw [add_sub_cancel,he,zero_mul,zero_add] at hh
    have h₀ : 0 ≤ s*f t := by rw [hh,←mul_assoc]; exact mul_nonneg hc hu
    calc
      |f t| = |s*f t| := by rw [abs_mul,hs,one_mul]
      _ = s*f t := abs_of_nonneg h₀
  · refine ⟨1,abs_one,?_⟩
    filter_upwards [(hf.continuousWithinAt (s:=Ici a)).eventually (lt_mem_nhds hr)] with t ht
    rw [abs_of_pos (show 0<f t from ht),one_mul]

private theorem sign_cost {x u s : ℝ} (hs : |s|=1) (hu : |u|=s*u) (hb : |u|≤1) :
    2*x*u ≤ |x|+s*x := by
  have hs' : s^2=1 := by rw [←sq_abs,hs,one_pow]
  have h₁ : |s*x|=|x| := by rw [abs_mul,hs,one_mul]
  have h₂ : x*u=s*x*|u| := by rw [hu]; linear_combination -x*u*hs'
  rw [mul_assoc,h₂,←h₁]
  rcases le_total 0 (s*x) with h|h
  · rw [abs_of_nonneg h]
    linarith only [mul_le_of_le_one_right h hb]
  · rw [abs_of_nonpos h]
    linarith only [mul_nonpos_of_nonpos_of_nonneg h (abs_nonneg u)]

private theorem corner_cost {x y a s t R : ℝ} (hw : (|x|+1/2)^2+(|y|+1/2)^2 ≤ R^2)
    (hs : |s|=1) (ht : |t|=1) (hc : |cos a|=s*cos a) (hd : |sin a|=t*sin a) :
    (support x y a+1)^2+((x-s/2)* -sin a+(y-t/2)*cos a)^2 ≤ R^2 := by
  have h₁ := sign_cost (x:=x) hs hc (abs_cos_le_one a)
  have h₂ := sign_cost (x:=y) ht hd (abs_sin_le_one a)
  have h₃ : s^2=1 := by rw [←sq_abs,hs,one_pow]
  have h₄ : t^2=1 := by rw [←sq_abs,ht,one_pow]
  have hp : support x y a=(x-s/2)*cos a+(y-t/2)*sin a := by rw [support,hc,hd]; ring
  have h₅ : (support x y a)^2+((x-s/2)* -sin a+(y-t/2)*cos a)^2 =
      (x-s/2)^2+(y-t/2)^2 := by
    rw [hp]
    linear_combination ((x-s/2)^2+(y-t/2)^2)*sin_sq_add_cos_sq a
  have h₆ : support x y a≤x*cos a+y*sin a-1/2 := by rw [support]; linarith only [tax_min a]
  linarith only [hw,h₁,h₂,h₃,h₄,h₅,h₆,sq_abs x,sq_abs y]

theorem support_deriv {x y R : ℝ} (hw : (|x|+1/2)^2+(|y|+1/2)^2 ≤ R^2) (a : ℝ) :
    ∃ d : ℝ, HasDerivWithinAt (support x y) d (Ici a) a ∧ (support x y a+1)^2+d^2 ≤ R^2 := by
  obtain ⟨s,hs,hc⟩ := right_sign cos a (-sin a) continuous_cos.continuousAt
    (fun u => by rw [cos_add]; ring)
  obtain ⟨t,ht,hd⟩ := right_sign sin a (cos a) continuous_sin.continuousAt (sin_add a)
  have h₁ := hc.self_of_nhdsWithin (le_refl a : a ∈ Ici a)
  have h₂ := hd.self_of_nhdsWithin (le_refl a : a ∈ Ici a)
  refine ⟨_,?_,corner_cost hw hs ht h₁ h₂⟩
  have h := ((hasDerivAt_cos a).const_mul (x-s/2)).add ((hasDerivAt_sin a).const_mul (y-t/2))
  apply h.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ (le_refl a)
  filter_upwards [hc,hd] with u hu hv
  change support x y u = (x-s/2)*cos u+(y-t/2)*sin u
  rw [support,hu,hv]
  ring

private theorem phase_bound {R d h : ℝ} (hr : 0 < R) (hc : (h+1)^2+d^2 ≤ R^2)
    (hm : |h+1| < R) :
    |1/√(1-((h+1)/R)^2)*(d/R)| ≤ 1 := by
  have h₀ := (sq_lt_sq₀ (abs_nonneg _) hr.le).mpr hm
  rw [sq_abs] at h₀
  have hp : 0 < 1-((h+1)/R)^2 := by
    rw [div_pow,sub_pos,div_lt_one (by positivity)]
    exact h₀
  have hq : 0 < R * √(1-((h+1)/R)^2) := mul_pos hr (sqrt_pos_of_pos hp)
  rw [one_div,←div_eq_inv_mul,div_div,abs_div,abs_of_pos hq,div_le_one hq]
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,mul_pow,sq_sqrt hp.le]
  field_simp
  linarith only [hc]

private theorem phase_deriv {x y R : ℝ} (hr : 0 < R)
    (hw : (|x|+1/2)^2+(|y|+1/2)^2 ≤ R^2)
    (hm : ∀ a, |support x y a+1| < R) (a : ℝ) :
    ∃ s : ℝ, HasDerivWithinAt (fun t => phase R (support x y t)) s (Ici a) a ∧ |s| ≤ 1 := by
  obtain ⟨d,hd,hc⟩ := support_deriv hw a
  refine ⟨_,?_,phase_bound hr hc (hm a)⟩
  have h₁ : -1 < (support x y a+1)/R := by
    rw [lt_div_iff₀ hr]; linarith only [(abs_lt.mp (hm a)).1]
  have h₂ : (support x y a+1)/R < 1 := by
    rw [div_lt_one hr]; exact (abs_lt.mp (hm a)).2
  exact (hasDerivAt_arcsin h₁.ne' h₂.ne).comp_hasDerivWithinAt a ((hd.add_const 1).div_const R)

theorem phase_lipschitz {x y R : ℝ} (hr : 0 < R)
    (hw : (|x|+1/2)^2+(|y|+1/2)^2 ≤ R^2)
    (hm : ∀ a, |support x y a+1| < R) {a b : ℝ} (ha : a ≤ b) :
    |phase R (support x y b) - phase R (support x y a)| ≤ b-a := by
  choose s hs hb using phase_deriv hr hw hm
  have hf : Continuous (fun t => phase R (support x y t)) := by
    unfold phase support
    fun_prop
  have h := norm_image_sub_le_of_norm_deriv_right_le_segment (a:=a) (b:=b) (C:=1)
    hf.continuousOn (fun t _ => hs t) (fun t _ => by simpa using hb t) b (right_mem_Icc.mpr ha)
  simpa only [Real.norm_eq_abs,one_mul] using h

end
end ElevenPilot
