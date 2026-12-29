module

public import ElevenSpanTrig

@[expose] public section

/-!
# Classification of outer-square arcs shorter than 43.25 degrees

Such an arc either comes from a center with both coordinates at
most 0.81 in absolute value, or comes from the two near edges and
has coordinate sum greater than 1.96 in the first quadrant.
-/
namespace ElevenOuter.Span
open Real
noncomputable section

private theorem small_sum (A B : ℝ) (hs : 0 ≤ A+B) (ht : A+B ≤ 96/100)
    (hw : (A+1)^2+(B+1)^2 ≤ (1107/500)^2) :
    A^2+B^2+2*K*A*B ≤ (1-K^2)*r^2 := by
  unfold K r
  linarith only [hw,ht,mul_nonneg hs (sub_nonneg.mpr ht)]

private theorem large_coordinate (x y : ℝ) (hx : 81/100 ≤ x) (hy : 1/2 ≤ y)
    (hn : 1 ≤ x^2+y^2) :
    (1-K^2)*r^2 ≤ (x+1/2)^2+(y+1/2)^2-2*K*(x+1/2)*(y+1/2) := by
  unfold K r
  rcases le_total (x+y) (1397/1000) with h | h
  · linarith only [hn,h,mul_nonneg (show 0 ≤ x+y-1 by linarith) (sub_nonneg.mpr h)]
  · let a := x-81/100
    let b := y-587/1000
    have hs : 0 ≤ a^2+b^2-2*(686/1000)*a*b := by
      linarith only [sq_nonneg (a-b),sq_nonneg a,sq_nonneg b]
    unfold a b at hs
    linarith only [hs,hx,h]

private theorem near_cap (A B : ℝ) (ha : 0 ≤ A) (ha' : A ≤ r) (hb' : B ≤ r)
    (ht : A+B ≤ 96/100) (hw : (A+1)^2+(B+1)^2 ≤ (1107/500)^2) :
    cap + S B ≤ π/2 - S A := by
  rcases le_or_gt 0 (A+B) with hs | hs
  · have ha₀ : -r ≤ A := by linarith [r_pos]
    have hb₀ : -r ≤ B := by linarith
    have hc := cos_sum ha₀ ha' hb₀ hb'
    have hi := perp ha₀ ha' hb₀ hb' K
    have hp := mul_nonneg (C_nonneg A) (C_nonneg B)
    have hrr : 0 < r^2 := pow_pos r_pos _
    have he := small_sum A B hs ht hw
    by_contra! hh
    have hlt := cos_lt_cos_of_nonneg_of_le_pi
      (show 0 ≤ π/2 - cap by linarith [cap_range.2,pi_pos])
      (show S A + S B ≤ π by linarith [S_max A,S_max B]) (by linarith only [hh])
    rw [cos_pi_div_two_sub] at hlt
    have hb := mul_lt_mul_of_pos_left (hlt.trans_le cap_sin) hrr
    have hsub : 0 ≤ (C A * C B)^2 - (K*r^2 + A*B)^2 := by
      rw [hi]
      exact mul_nonneg hrr.le (sub_nonneg.mpr he)
    have hh' : C A*C B < K*r^2 + A*B := by linarith only [hb,hc]
    exact (not_le.mpr ((sq_lt_sq₀ hp (hp.trans hh'.le)).mpr hh')) (sub_nonneg.mp hsub)
  · have h := S_mono (show A ≤ -B by linarith)
    rw [S_neg] at h
    linarith [cap_range.2,pi_pos]

private theorem far_cap (x y : ℝ) (hx : 81/100 ≤ x) (hy : 1/2 ≤ y)
    (hx' : x+1/2 ≤ r) (hy' : y+1/2 ≤ r) (hn : 1 ≤ x^2+y^2) :
    cap + (π/2 - S (x+1/2)) ≤ S (y+1/2) := by
  have ha : -r ≤ x+1/2 := by linarith [r_pos]
  have hb : -r ≤ y+1/2 := by linarith [r_pos]
  have hc := cos_sum ha hx' hb hy'
  have hi := perp ha hx' hb hy' (-K)
  have hrr : 0 < r^2 := pow_pos r_pos _
  have he := large_coordinate x y hx hy hn
  have hp : 0 ≤ -K*r^2+(x+1/2)*(y+1/2) := by
    unfold K r
    linarith only [hx,hy,mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  by_contra! hh
  have hlt := cos_lt_cos_of_nonneg_of_le_pi
    (add_nonneg (S_nonneg (by linarith : 0 ≤ x+1/2)) (S_nonneg (by linarith : 0 ≤ y+1/2)))
    (show π/2 + cap ≤ π by linarith [cap_range.2,pi_pos]) (by linarith)
  rw [cos_add,cos_pi_div_two,sin_pi_div_two,zero_mul,one_mul,zero_sub] at hlt
  have hbound := mul_lt_mul_of_pos_left (lt_of_le_of_lt (neg_le_neg cap_sin) hlt) hrr
  have hsub : (C (x+1/2)*C (y+1/2))^2 - (-K*r^2+(x+1/2)*(y+1/2))^2 ≤ 0 := by
    rw [hi]
    apply mul_nonpos_of_nonneg_of_nonpos hrr.le
    linarith only [he]
  have hh' : -K*r^2+(x+1/2)*(y+1/2) < C (x+1/2)*C (y+1/2) := by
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

theorem near_case {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x)
    (hn : 1 ≤ x^2+y^2) (hw : (x+1/2)^2+(y+1/2)^2 ≤ (1107/500)^2)
    (hshort : hi x y - lo x y < cap) (hx : 81/100 ≤ x) :
    196/100 < x+y ∧ hi x y = π/2 - S (x-1/2) ∧ lo x y = S (y-1/2) := by
  have hm : |y| ≤ x := by rwa [abs_of_nonneg hy]
  have hx' : x ≤ 5/3 := by nlinarith [sq_nonneg y]
  have ha : x-1/2 ≤ r := by unfold r; linarith
  have hb : y-1/2 ≤ r := by linarith
  have hh : hi x y = min (π/2 - S (x-1/2)) (S (y+1/2)) := by
    rw [hi,ite_eq_right (show ¬(y<0 ∧ x+1/2<r) from fun h => (not_lt.mpr hy) h.1),
      min_eq_left (arcsin_le_pi_div_two _),arccos_eq_pi_div_two_sub_arcsin]
    rfl
  have hl : hi x (-y) =
      min (-S (y-1/2)) (if -y<0 ∧ x+1/2<r then -arccos ((x+1/2)/r) else π/2) := by
    rw [hi,min_eq_right ((min_le_left _ _).trans (lower_control hy hx')),
      show -y+1/2 = -(y-1/2) by ring,neg_div,arcsin_neg]
    rfl
  have here : ¬(-y < 0 ∧ x+1/2 < r) := by
    intro h
    have hyl : 1/2 ≤ y := by simpa only [abs_of_nonneg hy] using (y_large hm hn h.2.le).le
    have hf := far_cap x y hx hyl h.2.le (by linarith [h.2]) hn
    have ho := chord (show (x+1/2)-(x-1/2)=1 by ring) h.2.le (by linarith [r_pos])
    have hr := near_cap (x-1/2) (y-1/2) (by linarith) ha hb
      (by have := h.2; unfold r at this; linarith) (by linarith only [hw])
    have hv := chord (show (y+1/2)-(y-1/2)=1 by ring) (by linarith [h.2])
      (by unfold r; linarith only [hy])
    rw [lo,hl,hh,ite_eq_left h,arccos_eq_pi_div_two_sub_arcsin] at hshort
    change min _ _ - -min _ (-(π/2-S (x+1/2))) < cap at hshort
    rcases le_total (π/2 - S (x-1/2)) (S (y+1/2)) with e|e
    · rw [min_eq_left e] at hshort
      rcases le_total (-S (y-1/2)) (-(π/2-S (x+1/2))) with e'|e'
      · rw [min_eq_left e'] at hshort; linarith only [hr,hshort]
      · rw [min_eq_right e'] at hshort; linarith only [ho,hshort]
    · rw [min_eq_right e] at hshort
      rcases le_total (-S (y-1/2)) (-(π/2-S (x+1/2))) with e'|e'
      · rw [min_eq_left e'] at hshort; linarith only [hv,hshort]
      · rw [min_eq_right e'] at hshort; linarith only [hf,hshort]
  have hL : lo x y = S (y-1/2) := by
    rw [lo,hl,ite_eq_right here,min_eq_left,neg_neg]
    have h := S_max (-(y-1/2))
    rwa [S_neg] at h
  have hU : hi x y = π/2 - S (x-1/2) := by
    rw [hh]
    apply min_eq_left
    by_contra! he
    rw [hL,hh,min_eq_right he.le] at hshort
    have hD : y+1/2 ≤ r := by
      by_contra! e
      rw [S_saturated e.le] at he
      linarith only [he,S_nonneg (show 0 ≤ x-1/2 by linarith)]
    exact (not_lt.mpr (chord (by ring) hD (by unfold r; linarith only [hy]))) hshort
  refine ⟨?_,hU,hL⟩
  by_contra! h
  rw [hL,hU] at hshort
  have hr := near_cap (x-1/2) (y-1/2) (by linarith) ha hb
    (by linarith only [h]) (by linarith only [hw])
  linarith only [hshort,hr]

theorem radial_limit {x y : ℝ} (hxy : |y| ≤ x) (hn : 1 ≤ x^2+y^2)
    (hw : (x+1/2)^2+(|y|+1/2)^2 ≤ (1107/500)^2)
    (hshort : hi x y - lo x y < cap) : x^2+y^2 ≤ (157/100)^2 := by
  rcases le_total x (81/100) with ha | ha
  · have h := pow_le_pow_left₀ (abs_nonneg y) (hxy.trans ha) 2
    have h' := pow_le_pow_left₀ ((abs_nonneg y).trans hxy) ha 2
    rw [sq_abs] at h
    linarith
  · have he : hi x |y| - lo x |y| < cap := by
      rcases le_total 0 y with h|h
      · rwa [abs_of_nonneg h]
      · rw [abs_of_nonpos h,lo,neg_neg,sub_neg_eq_add,add_comm]
        rwa [lo,sub_neg_eq_add] at hshort
    have ht := (near_case (abs_nonneg y) hxy (by rwa [sq_abs]) hw he ha).1
    linarith only [hw,sq_abs y,ht]

end
end ElevenOuter.Span
