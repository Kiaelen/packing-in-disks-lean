module

public import ElevenSpanCases

@[expose] public section

/-!
# A second test circle for the two near-edge case

Write A and B for the signed near-edge coordinates. With t=A+B,
d=A-B, the wall gives t²+d²+4t ≤ 5.803592. This supplies a useful
affine majorant on 0.96 ≤ t ≤ 1.1311 after taking a tangent of t².
-/
namespace ElevenOuter.Span
open Real
noncomputable section

structure Region (A B : ℝ) : Prop where
  total : 96/100 ≤ A+B
  wall : (A+1)^2+(B+1)^2 ≤ (1107/500)^2

variable {A B : ℝ}

theorem Region.symm (h : Region A B) : Region B A :=
  ⟨by linarith only [h.total],by linarith only [h.wall]⟩

theorem Region.bounds (h : Region A B) :
    -(31:ℝ)/1000 ≤ A ∧ A ≤ 992/1000 := by
  have hd : |A-B| ≤ 1022/1000 := by
    nlinarith only [sq_abs (A-B),pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 96/100) h.total 2,
      h.total,h.wall]
  have hb : -(31:ℝ)/1000 ≤ B := by linarith only [h.total,(abs_le.mp hd).2]
  exact ⟨by linarith only [h.total,(abs_le.mp hd).1],by nlinarith only [hb,h.wall]⟩

private theorem quadratic (t d : ℝ) (ht : 96/100 ≤ t)
    (hw : t^2+d^2+4*t ≤ 5803592/1000000) :
    ((836/1000)*(t+d)/2)^2 + ((t-d)/2+741/1000*(t+d)/2)^2 ≤
      (836/1000)^2*r^2 := by
  have hm : t ≤ 11311/10000 := by nlinarith only [hw,sq_nonneg d]
  have hu : t*d ≤ 11311/10000*|d| := by
    have hp : 0 ≤ t := by linarith only [ht]
    exact (mul_le_mul_of_nonneg_left (le_abs_self d) hp).trans
      (mul_le_mul_of_nonneg_right hm (abs_nonneg _))
  have e : ((836/1000)*(t+d)/2)^2 + ((t-d)/2+741/1000*(t+d)/2)^2 ≤
      933/1000*t^2 + 125/1000*(11311/10000)*|d| + 192/1000*d^2 := by
    linarith only [hu,abs_nonneg d,sq_nonneg t,sq_nonneg d]
  have g : 62622/10000*t+d^2 ≤ 5803592/1000000+(11311/10000)^2 := by
    linarith only [hw,sq_nonneg (t-11311/10000)]
  unfold r
  linarith only [e,g,mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hm),
    sq_nonneg (|d|-60/100),sq_abs d,sq_nonneg d,abs_nonneg d]

theorem Region.cross (h : Region A B) : B+741/1000*A ≤ 836/1000*C A := by
  have hq := quadratic (A+B) (A-B) h.total (by linarith only [h.wall])
  have ht := C_sq (a:=A) (by unfold r; linarith only [h.bounds.1])
    (by unfold r; linarith only [h.bounds.2])
  by_contra! hh
  have h₁ : 0 ≤ 836/1000*C A := mul_nonneg (by norm_num) (C_nonneg A)
  linarith only [hq,ht,(sq_lt_sq₀ h₁ (h₁.trans hh.le)).mpr hh]

theorem Region.leg (h : Region A B) : 88/100 ≤ C A ∧ C A ≤ 1333/1000 := by
  have ht := C_sq (a:=A) (by unfold r; linarith only [h.bounds.1])
    (by unfold r; linarith only [h.bounds.2])
  unfold r at ht
  have ⟨hl,hu⟩ := h.bounds
  constructor
  · nlinarith only [ht,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu),C_nonneg A,hl,hu]
  · nlinarith only [ht,sq_nonneg A]

theorem Region.angle (h : Region A B) :
    0 ≤ S A + halfSpan ∧ S A + halfSpan ≤ π/2 := by
  have hc : 992/1000 < r*cos halfSpan := by
    have h₁ := c₁_bounds.1
    unfold c₁ R r at h₁
    unfold r
    linarith
  have hlo : -(π/2) < -halfSpan := by unfold halfSpan; linarith [pi_pos]
  have hhi : halfSpan < π/2 := by linarith
  have hp : 0 < halfSpan := by unfold halfSpan; positivity
  have hl : -halfSpan ≤ S A := by
    rw [S,le_arcsin_iff_sin_le' ⟨hlo,by linarith [pi_pos]⟩,sin_neg,le_div_iff₀ r_pos]
    have h₁ := s₁_bounds.1
    unfold s₁ R r at h₁
    unfold r
    linarith only [h₁,h.bounds.1]
  have hu : S A ≤ π/2-halfSpan := by
    rw [S,arcsin_le_iff_le_sin' ⟨by linarith [pi_pos],by linarith⟩,
      sin_pi_div_two_sub,div_le_iff₀ r_pos]
    linarith only [hc,h.bounds.2]
  exact ⟨by linarith,by linarith⟩

theorem Region.coords (h : Region A B) :
    |R*sin (S A+halfSpan)-(A+1/2)| < 1/2 ∧
    |R*cos (S A+halfSpan)-(B+1/2)| < 1/2 := by
  have he : sin (S A) = A/r := by
    rw [eq_div_iff r_pos.ne',mul_comm]
    exact sin_S (by unfold r; linarith only [h.bounds.1]) (by unfold r; linarith only [h.bounds.2])
  have h₁ : R*sin (S A+halfSpan) = c₁*A+s₁*C A := by
    rw [sin_add,he,c₁,s₁,C]
    have := r_pos
    field_simp
  have h₂ : R*cos (S A+halfSpan) = c₁*C A-s₁*A := by
    rw [cos_add,he,c₁,s₁,C]
    have := r_pos
    field_simp
  obtain ⟨hl,hu⟩ := h.bounds
  obtain ⟨hc,hc'⟩ := c₁_bounds
  obtain ⟨hs,hs'⟩ := s₁_bounds
  obtain ⟨hd,hd'⟩ := h.leg
  have hC := C_nonneg A
  have hs₀ : s₁ ≤ 1 := by linarith
  have hc₀ : c₁ ≤ 1 := by linarith
  rw [h₁,h₂,abs_lt,abs_lt]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · linarith only [mul_nonneg (sub_nonneg.mpr hc₀) (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_right hs hC,hd,hc]
  · linarith only [mul_nonneg (sub_nonneg.mpr hc₀) (sub_nonneg.mpr hl),
      mul_le_mul_of_nonneg_right hs' hC,hd',hc]
  · linarith only [mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr hl),hs,
      mul_le_mul_of_nonneg_right hc hC,h.cross,hd]
  · linarith only [mul_nonneg (sub_nonneg.mpr hs₀) (sub_nonneg.mpr hu),hs,
      mul_le_mul_of_nonneg_right hc' hC,h.total,hd']

end
end ElevenOuter.Span
