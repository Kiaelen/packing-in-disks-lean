module

public import ElevenArcSide

@[expose] public section

/-!
# The full outer arc has width at least 40730/1024 degrees

For the near sides the disk constraint gives a convex majorant in
the sum of the two signed offsets. For the far sides a lower bound
on the center norm takes over. Opposite sides use the chord bound.
-/
namespace ElevenOuter
open Real
noncomputable section

theorem near_quadratic (A B : ℝ) (hs : 0 ≤ A+B)
    (hw : (A+1)^2+(B+1)^2 ≤ (1107/500)^2) :
    A^2+B^2+2*s*A*B ≤ (1-s^2)*r^2 := by
  have ht : A+B ≤ 11311/10000 := by
    by_contra! hn
    linarith only [hw,sq_nonneg (A-B),
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 11311/10000) hn.le 2,hn]
  unfold s r
  linarith only [hw,ht,mul_nonneg hs (sub_nonneg.mpr ht)]

theorem far_quadratic (x y : ℝ) (hs : 1 ≤ x+y) (hn : 1 ≤ x^2+y^2) :
    (1-s^2)*r^2 ≤ (x+1/2)^2+(y+1/2)^2-2*s*(x+1/2)*(y+1/2) := by
  unfold s r
  rcases le_total (x+y) (141421/100000) with h | h
  · linarith only [hn,h,mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr h)]
  · linarith only [h,sq_nonneg (x-y),pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 141421/100000) h 2]

theorem near (A B : ℝ) (ha : 0 ≤ A) (ha' : A ≤ r) (hb' : B ≤ r)
    (hw : (A+1)^2+(B+1)^2 ≤ (1107/500)^2) :
    strongWidth + S B ≤ π/2 - S A := by
  rcases le_or_gt 0 (A+B) with hs | hs
  · have ha₀ : -r ≤ A := by linarith [r_pos]
    have hb₀ : -r ≤ B := by linarith
    have hc := cos_sum ha₀ ha' hb₀ hb'
    have hi := perp ha₀ ha' hb₀ hb' s
    have hp := mul_nonneg (C_nonneg A) (C_nonneg B)
    have hrr : 0 < r^2 := pow_pos r_pos _
    have he := near_quadratic A B hs hw
    by_contra! hh
    have hlt := cos_lt_cos_of_nonneg_of_le_pi
      (show 0 ≤ π/2 - strongWidth by linarith [strong_range.2,pi_pos])
      (show S A + S B ≤ π by linarith [S_max A,S_max B]) (by linarith only [hh])
    rw [cos_pi_div_two_sub] at hlt
    have hb := mul_lt_mul_of_pos_left (hlt.trans_le strong_sin) hrr
    have hsub : 0 ≤ (C A * C B)^2 - (s*r^2 + A*B)^2 := by
      rw [hi]
      exact mul_nonneg hrr.le (sub_nonneg.mpr he)
    have hh' : C A*C B < s*r^2 + A*B := by linarith only [hb,hc]
    exact (not_le.mpr ((sq_lt_sq₀ hp (hp.trans hh'.le)).mpr hh')) (sub_nonneg.mp hsub)
  · have h := S_mono (show A ≤ -B by linarith)
    rw [S_neg] at h
    linarith [strong_range.2,pi_pos]

theorem far (x y : ℝ) (hx : 7/10 ≤ x) (hy : 1/2 ≤ y)
    (hx' : x+1/2 ≤ r) (hy' : y+1/2 ≤ r) (hn : 1 ≤ x^2+y^2) :
    strongWidth + (π/2 - S (x+1/2)) ≤ S (y+1/2) := by
  have ha : -r ≤ x+1/2 := by linarith [r_pos]
  have hb : -r ≤ y+1/2 := by linarith [r_pos]
  have hc := cos_sum ha hx' hb hy'
  have hi := perp ha hx' hb hy' (-s)
  have hrr : 0 < r^2 := pow_pos r_pos _
  have he := far_quadratic x y (by linarith) hn
  have hp : 0 ≤ -s*r^2+(x+1/2)*(y+1/2) := by
    unfold s r
    linarith only [hx,hy,mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  by_contra! hh
  have hlt := cos_lt_cos_of_nonneg_of_le_pi
    (add_nonneg (S_nonneg (by linarith : 0 ≤ x+1/2)) (S_nonneg (by linarith : 0 ≤ y+1/2)))
    (show π/2 + strongWidth ≤ π by linarith [strong_range.2,pi_pos]) (by linarith)
  rw [cos_add,cos_pi_div_two,sin_pi_div_two,zero_mul,one_mul,zero_sub] at hlt
  have hbound := mul_lt_mul_of_pos_left (lt_of_le_of_lt (neg_le_neg strong_sin) hlt) hrr
  have hsub : (C (x+1/2)*C (y+1/2))^2 - (-s*r^2+(x+1/2)*(y+1/2))^2 ≤ 0 := by
    rw [hi]
    apply mul_nonpos_of_nonneg_of_nonpos hrr.le
    linarith only [he]
  have hh' : -s*r^2+(x+1/2)*(y+1/2) < C (x+1/2)*C (y+1/2) := by
    linarith only [hbound,hc]
  exact (not_le.mpr ((sq_lt_sq₀ hp (hp.trans hh'.le)).mpr hh')) (sub_nonpos.mp hsub)

private theorem lower_control {x y : ℝ} (hy : 0 ≤ y) (hx : x ≤ 5/3) :
    arcsin ((-y+1/2)/r) ≤ arccos ((x-1/2)/r) := by
  have hp : |S (1/2)| < π/2 := by
    rw [abs_of_nonneg (S_nonneg (by norm_num)),S,arcsin_lt_pi_div_two,div_lt_one r_pos]
    norm_num [r]
  have he : x-1/2 < C (1/2) := by
    have hs := C_sq (show -r ≤ 1/2 by norm_num [r]) (by norm_num [r])
    unfold r at hs
    nlinarith [C_nonneg (1/2)]
  exact (S_mono (show -y+1/2 ≤ 1/2 by linarith)).trans
    ((le_abs_self _).trans ((above_near hp).mpr he).le)

private theorem width_positive {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (hn : 1 ≤ x^2+y^2)
    (hw : (x+1/2)^2+(y+1/2)^2 ≤ (1107/500)^2) :
    strongWidth ≤ hi x y - lo x y := by
  have hm : |y| ≤ x := by rwa [abs_of_nonneg hy]
  have hx := x_min hm hn
  have hx' : x ≤ 5/3 := by nlinarith [sq_nonneg y]
  have ha : x-1/2 ≤ r := by unfold r; linarith
  have hb : y-1/2 ≤ r := by linarith
  have hr := near (x-1/2) (y-1/2) (by linarith) ha hb (by linarith only [hw])
  have hh : hi x y = min (π/2 - S (x-1/2)) (S (y+1/2)) := by
    rw [hi,ite_eq_right (show ¬(y<0 ∧ x+1/2<r) from fun h => (not_lt.mpr hy) h.1),
      min_eq_left (arcsin_le_pi_div_two _),arccos_eq_pi_div_two_sub_arcsin]
    rfl
  have hv : strongWidth + S (y-1/2) ≤ hi x y := by
    rw [hh,le_min_iff]
    refine ⟨hr,?_⟩
    rcases le_total (y+1/2) r with h | h
    · linarith only [opposite (show (y+1/2)-(y-1/2)=1 by ring) h
        (by unfold r; linarith only [hy])]
    · rw [S_saturated h]
      linarith only [hr,S_nonneg (show 0 ≤ x-1/2 by linarith)]
  have h₁ : strongWidth-hi x y ≤ arcsin ((-y+1/2)/r) := by
    rw [show -y+1/2 = -(y-1/2) by ring,neg_div,arcsin_neg]
    unfold S at hv
    linarith
  rw [lo,sub_neg_eq_add,←sub_le_iff_le_add',hi.eq_def x (-y),le_min_iff,le_min_iff]
  refine ⟨h₁.trans (lower_control hy hx'),h₁,?_⟩
  split
  · next h =>
    have hyl : 1/2 ≤ y := by simpa only [abs_of_nonneg hy] using (y_large hm hn h.2.le).le
    have hf := far x y hx hyl h.2.le (by linarith [h.2]) hn
    have ho := opposite (show (x+1/2)-(x-1/2)=1 by ring) h.2.le (by linarith [r_pos])
    rw [arccos_eq_pi_div_two_sub_arcsin,sub_le_comm,hh,le_min_iff]
    change _ - -(π/2-S (x+1/2)) ≤ _ ∧ _ - -(π/2-S (x+1/2)) ≤ _
    constructor <;> linarith only [hf,ho]
  · exact h₁.trans (arcsin_le_pi_div_two _)

theorem width_strong {x y : ℝ} (hxy : |y| ≤ x) (hn : 1 ≤ x^2+y^2)
    (hw : (x+1/2)^2+(|y|+1/2)^2 ≤ (1107/500)^2) :
    strongWidth ≤ hi x y - lo x y := by
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h] at hw hxy
    exact width_positive h hxy hn hw
  · rw [abs_of_nonpos h] at hw hxy
    have ht := width_positive (neg_nonneg.mpr h) hxy (by rwa [neg_sq]) hw
    rw [lo,neg_neg,sub_neg_eq_add,add_comm] at ht
    rwa [lo,sub_neg_eq_add]

end
end ElevenOuter
