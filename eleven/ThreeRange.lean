module
public import DiskTwelveCore

@[expose] public section
/-! ## Endpoint tests for projections on a quarter circle -/
namespace Twelve.Three
open Real
noncomputable section

private theorem span_end {x y a t : ℝ} (hf : 0 ≤ x*cos t+y*sin t)
    (hd : 0 ≤ (y*cos t-x*sin t)*sin (t-a)) :
    x*cos a+y*sin a ≤ x*cos t+y*sin t := by
  have id : (x*cos t+y*sin t) * cos (t-a) - (y*cos t-x*sin t)*sin (t-a)
      = x*cos a+y*sin a := by
    rw [cos_sub,sin_sub]
    linear_combination (x*cos a+y*sin a) * sin_sq_add_cos_sq t
  rw [← id]
  exact (sub_le_self _ hd).trans (mul_le_of_le_one_right hf (cos_le_one _))

private theorem first_quarter {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : 0 ≤ t) (ht' : t ≤ π/2) : 0 ≤ x*cos t+y*sin t :=
  add_nonneg (mul_nonneg hx (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],ht'⟩))
    (mul_nonneg hy (sin_nonneg_of_nonneg_of_le_pi ht (by linarith [pi_pos])))

private theorem upper_right {x y l u : ℝ} (hx : x ≤ 0) (hy : 0 ≤ y)
    (hl : 0 ≤ l) (hu : u ≤ π/2) (hle : l ≤ u) :
    x*cos l+y*sin l ≤ x*cos u+y*sin u := by
  exact add_le_add (mul_le_mul_of_nonpos_left
      (cos_le_cos_of_nonneg_of_le_pi hl (by linarith [pi_pos]) hle) hx)
    (mul_le_mul_of_nonneg_left
      (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hu hle) hy)

private theorem at_end {x y l t u : ℝ}
    (h : 0 ≤ l ∧ l ≤ t ∧ t ≤ u ∧ u ≤ π/2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x*cos l+y*sin l ≤ x*cos t+y*sin t ∨ x*cos u+y*sin u ≤ x*cos t+y*sin t := by
  obtain ⟨hl,hlt,htu,hu⟩ := h
  have ht := first_quarter hx hy (hl.trans hlt) (htu.trans hu)
  rcases le_total (x*sin t) (y*cos t) with hh|hh
  · exact .inl (span_end ht (mul_nonneg (sub_nonneg.mpr hh)
      (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]))))
  · exact .inr (span_end ht (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hh)
      (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [pi_pos]))))

theorem form_lower {x y z l t u : ℝ} (h : 0 ≤ l ∧ l ≤ t ∧ t ≤ u ∧ u ≤ π/2)
    (h₁ : z ≤ x*cos l+y*sin l) (h₂ : z ≤ x*cos u+y*sin u) (h₃ : 0 ≤ x ∨ 0 ≤ y) :
    z ≤ x*cos t+y*sin t := by
  obtain ⟨hl,hlt,htu,hu⟩ := h
  rcases le_total 0 x with hx|hx
  · rcases le_total 0 y with hy|hy
    · rcases at_end ⟨hl,hlt,htu,hu⟩ hx hy with a|a
      exact h₁.trans a
      exact h₂.trans a
    · have aux := upper_right (neg_nonpos.mpr hx) (neg_nonneg.mpr hy) (hl.trans hlt) hu htu
      linarith
  · rcases h₃ with h'|h'
    · have e := le_antisymm hx h'
      subst x
      rcases le_total 0 y with hy|hy
      · exact h₁.trans (upper_right le_rfl hy hl (htu.trans hu) hlt)
      · have aux := upper_right (x:=0) le_rfl (neg_nonneg.mpr hy) (hl.trans hlt) hu htu
        linarith
    · exact h₁.trans (upper_right hx h' hl (htu.trans hu) hlt)

theorem form_upper {x y z t u : ℝ} (h : 0 ≤ t ∧ t ≤ u ∧ u ≤ π/2)
    (h₀ : x < z) (h₁ : x*cos u + y*sin u < z)
    (h₂ : x ≤ 0 ∨ y ≤ 0 ∨ x*sin u ≤ y*cos u ∨ (0 ≤ z ∧ x^2+y^2 < z^2)) :
    x*cos t+y*sin t < z := by
  obtain ⟨ht,htu,hu⟩ := h
  by_cases hx : x ≤ 0
  · rcases le_total 0 y with hy|hy
    · exact (upper_right hx hy ht hu htu).trans_lt h₁
    · rcases at_end ⟨le_rfl,ht,htu,hu⟩ (neg_nonneg.mpr hx) (neg_nonneg.mpr hy) with he|he
      · rw [cos_zero,sin_zero] at he
        linarith
      · linarith
  by_cases hy : y ≤ 0
  · have he := upper_right (neg_nonpos.mpr (le_of_not_ge hx)) (neg_nonneg.mpr hy) le_rfl
       (htu.trans hu) ht
    rw [cos_zero,sin_zero] at he
    linarith
  rcases (h₂.resolve_left hx).resolve_left hy with hd|⟨hz,hz'⟩
  · exact (span_end (first_quarter (le_of_not_ge hx) (le_of_not_ge hy) (ht.trans htu) hu)
      (mul_nonneg (sub_nonneg.mpr hd)
        (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr htu) (by linarith [pi_pos])))).trans_lt h₁
  · have he : (x*cos t+y*sin t)^2+(y*cos t-x*sin t)^2 = x^2+y^2 := by
      linear_combination (x^2+y^2) * sin_sq_add_cos_sq t
    by_contra! hn
    nlinarith only [he,sq_nonneg (y*cos t-x*sin t),hz',pow_le_pow_left₀ hz hn 2]

end
end Twelve.Three
