module

public import TenArcTrig

@[expose] public section

/-!
# Endpoint comparisons for the ten-square test circle

The two perpendicular cases use a single cosine identity. The squared
inequalities and their exact equality conditions come from Ten.Geometry.
-/
namespace Twelve.TenArc
open Real Ten
noncomputable section

theorem near (A B : ℝ) (ha : 0 ≤ A)
    (har : A ≤ r) (hbr : B ≤ r) (hw : (A+1)^2+(B+1)^2 ≤ 9/2) :
    S A + S B ≤ π/4 ∧ (S A + S B = π/4 → A=1/2 ∧ B=1/2) := by
  rcases le_or_gt 0 (A+B) with hs|hs
  · have hal : -r ≤ A := by linarith [r_pos]
    have hbl : -r ≤ B := by linarith [r_approx.1]
    have hc := cos_sum hal har hbl hbr
    have hi := perp_identity hal har hbl hbr u u_bounds.1
    have hp := mul_nonneg (C_nonneg A) (C_nonneg B)
    have hrr : 0 < r^2 := pow_pos r_pos _
    obtain ⟨he,heq⟩ := near_edges A B hs hw
    have hg := S_mono (show -B ≤ A by linarith)
    rw [S_neg] at hg
    constructor
    · by_contra! hh
      have hlt := cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos])
        (by linarith [S_max A,S_max B]) hh
      have hbound := mul_lt_mul_of_pos_left hlt hrr
      rw [hc, show cos (π/4) = u from cos_pi_div_four] at hbound
      have hsub : 0 ≤ (C A * C B)^2 - (u*r^2 + A*B)^2 := by
        rw [hi]
        exact mul_nonneg hrr.le (sub_nonneg.mpr he)
      exact (not_le.mpr (sq_lt_sq₀ hp (by linarith) |>.mpr
        (show C A * C B < u*r^2 + A*B by linarith))) (sub_nonneg.mp hsub)
    · intro ee
      rw [ee,show cos (π/4) = u from cos_pi_div_four] at hc
      rw [show C A * C B = u*r^2 + A*B by linarith,sub_self] at hi
      exact heq (sub_eq_zero.mp ((mul_eq_zero.mp hi.symm).resolve_left hrr.ne')).symm
  · have hg := S_mono (show A ≤ -B by linarith)
    rw [S_neg] at hg
    constructor
    · linarith [pi_pos]
    · intro h
      exfalso
      linarith [pi_pos]

theorem far (x y : ℝ) (ha : u ≤ x) (hb : 1/2 ≤ y)
    (har : x+1/2 ≤ r) (hbr : y+1/2 ≤ r) (hd : 1 ≤ x^2+y^2) :
    3*π/4 ≤ S (x+1/2) + S (y+1/2) ∧
    (S (x+1/2) + S (y+1/2) = 3*π/4 → x=u ∧ y=u) := by
  have hal : -r ≤ x+1/2 := by linarith [r_pos,u_pos]
  have hbl : -r ≤ y+1/2 := by linarith [r_pos]
  have hc := cos_sum hal har hbl hbr
  have hi := perp_identity hal har hbl hbr (-u) (by rw [neg_sq,u_bounds.1])
  have hrr : 0 < r^2 := pow_pos r_pos _
  have hp : 0 ≤ -u*r^2 + (x+1/2)*(y+1/2) := by
    nlinarith [ur, u_pos]
  obtain ⟨he,heq⟩ := far_edges x y (by linarith [u_bounds.2.1]) hd
  constructor
  · by_contra! hh
    have hlt := cos_lt_cos_of_nonneg_of_le_pi
      (add_nonneg (S_nonneg (by linarith [u_pos])) (S_nonneg (by linarith)))
      (by linarith [pi_pos]) hh
    have hbound := mul_lt_mul_of_pos_left hlt hrr
    rw [hc,cos_3pi] at hbound
    have hsub : (C (x+1/2) * C (y+1/2))^2 - (-u*r^2 + (x+1/2)*(y+1/2))^2 ≤ 0 := by
      rw [hi]
      apply mul_nonpos_of_nonneg_of_nonpos hrr.le
      linarith only [he]
    exact (not_le.mpr ((sq_lt_sq₀ hp (mul_nonneg (C_nonneg _) (C_nonneg _))).mpr
      (show -u*r^2 + (x+1/2)*(y+1/2) < C (x+1/2) * C (y+1/2) by linarith))) (sub_nonpos.mp hsub)
  · intro ee
    rw [ee,cos_3pi] at hc
    rw [show C (x+1/2)*C (y+1/2) = -u*r^2 + (x+1/2)*(y+1/2) by linarith,sub_self] at hi
    apply heq
    linarith only [sub_eq_zero.mp ((mul_eq_zero.mp hi.symm).resolve_left hrr.ne')]

end
end Twelve.TenArc
