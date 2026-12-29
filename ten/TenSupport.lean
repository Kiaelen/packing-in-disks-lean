module

public import TenArcTrig

@[expose] public section

/-!
# Angular endpoint support at a high supporting line

Orient the two frame axes towards the chosen unit normal. At normal
height at least 0.896 the lower corner of the square has one positive
coordinate and one strictly negative coordinate. The latter allows two
different wall estimates according to the signed transverse coordinate
of an occupied point.
-/
namespace Twelve.TenArc
open Real
noncomputable section

private theorem highAxis (A B u v : ℝ) (hu : u^2+v^2 = 1)
    (hu0 : 0 ≤ u) (hv0 : 0 ≤ v)
    (hw : (A+1)^2+(B+1)^2 ≤ 9/2) (hl : 896/1000 ≤ u*A+v*B) :
    896/1000 ≤ A ∨ 896/1000 ≤ B := by
  have hu1 : u ≤ 1 := by nlinarith [sq_nonneg v]
  have hv1 : v ≤ 1 := by nlinarith [sq_nonneg u]
  rcases le_total 0 A with ha|ha
  · rcases le_total 0 B with hb|hb
    · exfalso
      have hs : 896/1000 ≤ A+B :=
        hl.trans (add_le_add (mul_le_of_le_one_left ha hu1) (mul_le_of_le_one_left hb hv1))
      have hh : (u*A+v*B)^2+(u*B-v*A)^2 = A^2+B^2 := by
        linear_combination (A^2+B^2)*hu
      nlinarith only [hw,hs,hh,sq_nonneg (u*B-v*A),
        pow_le_pow_left₀ (by norm_num) hl 2]
    · left
      linarith only [hl,mul_nonpos_of_nonneg_of_nonpos hv0 hb,mul_le_of_le_one_left ha hu1]
  · right
    have h1 := mul_nonpos_of_nonneg_of_nonpos hu0 ha
    have hb : 0 ≤ B := by
      by_contra! hh
      linarith [mul_nonpos_of_nonneg_of_nonpos hv0 hh.le]
    linarith only [hl,h1,mul_le_of_le_one_left hb hv1]

private theorem frontBound (A B u v : ℝ) (hu : u^2+v^2 = 1)
    (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hA : 896/1000 ≤ A) (hB : B ≤ -(4/100)) :
    (u*A+v*B+1)^2 + (u*(B+1)-v*A)^2 ≤ (A+1)^2+(B+1)^2 := by
  have h1 : 0 ≤ 2*A*(1-u)*(1-v) :=
    mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hu1)) (sub_nonneg.mpr hv1)
  have hb := mul_nonpos_of_nonpos_of_nonneg (show B ≤ 0 by linarith) (sub_nonneg.mpr hv1)
  have h2 : 0 ≤ v*(2*A+v-2*B*(1-v)) := mul_nonneg hv0 (by linarith)
  linear_combination (A^2+(B+1)^2)*hu + h1 + h2

private theorem rearBound (A B u v : ℝ) (hu : u^2+v^2 = 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hA : 896/1000 ≤ A) (hB : B ≤ -(4/100)) :
    (u*A+v*B+1)^2 + (v*(1307/1000)-u*B)^2 ≤ (A+1)^2+B^2 := by
  have h1 : v^2*A ≤ 2*(1-u)*A :=
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (1-u)]) (by linarith)
  have h2 : v^2*((1307/1000)^2-A^2-A) ≤ v^2*(11/1000) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg v)
  have h3 : v^2*(11/1000) ≤ v*(11/1000) := by nlinarith
  have hc : (58/100:ℝ) ≤ 1-u*(1307/1000-A) := by
    nlinarith [mul_le_mul_of_nonneg_left hA hu0]
  have h4 : v*(11/1000) ≤ 2*v*(-B)*(1-u*(1307/1000-A)) := by
    rw [show 2*v*(-B)*(1-u*(1307/1000-A)) = v*((-B)*(1-u*(1307/1000-A))*2) by ring]
    apply mul_le_mul_of_nonneg_left _ hv0
    nlinarith [mul_le_mul (show (4/100:ℝ) ≤ -B by linarith) hc
      (by norm_num) (show 0 ≤ -B by linarith)]
  linear_combination (A^2+B^2)*hu + h1 + h2 + h3 + h4

private theorem primary (A B u v a b h : ℝ)
    (hw : (A+1)^2+(B+1)^2 ≤ 9/2) (hw' : (A+1)^2+B^2 ≤ 9/2)
    (hu : u^2+v^2 = 1) (hu0 : 0 ≤ u) (hv0 : 0 ≤ v)
    (ha : A ≤ a) (hb : B ≤ b) (hb' : b ≤ B+1)
    (hr : a^2+b^2 = 1+ Real.sqrt 2/2) (hlo : 896/1000 ≤ h)
    (hh : h ≤ u*A+v*B) (hA : 896/1000 ≤ A) :
    (h+1)^2 ≤ 2793/1000+(u*a+v*b)^2 := by
  have hu1 : u ≤ 1 := by nlinarith [sq_nonneg v]
  have hv1 : v ≤ 1 := by nlinarith [sq_nonneg u]
  have hB : B ≤ -(4/100) := by nlinarith
  have hproj : (h+1)^2 ≤ (u*A+v*B+1)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have hcross : (h+1)^2+(u*b-v*a)^2 ≤ 9/2 := by
    rcases le_total 0 (u*b-v*a) with hT | hT
    · have ht : u*b-v*a ≤ u*(B+1)-v*A :=
        sub_le_sub (mul_le_mul_of_nonneg_left hb' hu0) (mul_le_mul_of_nonneg_left ha hv0)
      exact (add_le_add hproj (pow_le_pow_left₀ hT ht 2)).trans
        ((frontBound A B u v hu hu1 hv0 hv1 hA hB).trans hw)
    · have hK : a ≤ 1307/1000 := by
        change a^2+b^2 = 1+Ten.u at hr
        nlinarith [sq_nonneg b,u_approx.2]
      have ht : v*a-u*b ≤ v*(1307/1000)-u*B :=
        sub_le_sub (mul_le_mul_of_nonneg_left hK hv0) (mul_le_mul_of_nonneg_left hb hu0)
      rw [show u*b-v*a = -(v*a-u*b) by ring,neg_sq]
      exact (add_le_add hproj (pow_le_pow_left₀ (by linarith) ht 2)).trans
        ((rearBound A B u v hu hu0 hu1 hv0 hv1 hA hB).trans hw')
  have hi : (u*a+v*b)^2+(u*b-v*a)^2 = a^2+b^2 := by
    linear_combination (a^2+b^2)*hu
  change a^2+b^2 = 1+Ten.u at hr
  linarith only [hi,hr,hcross,u_approx.1]

private theorem normalSupport (x y u v a b : ℝ)
    (hc : (|x| + 1/2)^2 + (|y| + 1/2)^2 ≤ 9/2)
    (hu : u^2+v^2 = 1) (hu0 : 0 ≤ u) (hv0 : 0 ≤ v)
    (ha : |a-x| ≤ 1/2) (hb : |b-y| ≤ 1/2)
    (hr : a^2+b^2 = 1+ Real.sqrt 2/2)
    (h : ℝ) (hlo : 896/1000 ≤ h) (hh : h ≤ u*x+v*y-(u+v)/2) :
    (h+1)^2 ≤ 2793/1000+(u*a+v*b)^2 := by
  let A := x-1/2
  let B := y-1/2
  have h1 : (A+1)^2 ≤ (|x|+1/2)^2 := by unfold A; nlinarith [sq_abs x,le_abs_self x]
  have h2 : A^2 ≤ (|x|+1/2)^2 := by unfold A; nlinarith [sq_abs x,neg_le_abs x]
  have h3 : (B+1)^2 ≤ (|y|+1/2)^2 := by unfold B; nlinarith [sq_abs y,le_abs_self y]
  have h4 : B^2 ≤ (|y|+1/2)^2 := by unfold B; nlinarith [sq_abs y,neg_le_abs y]
  have hw := (add_le_add h1 h3).trans hc
  have hh' : h ≤ u*A+v*B := by unfold A B; linarith only [hh]
  obtain ⟨ha1,ha2⟩ := abs_le.mp ha
  obtain ⟨hb1,hb2⟩ := abs_le.mp hb
  rcases highAxis A B u v hu hu0 hv0 hw (hlo.trans hh') with hA|hB
  · exact primary A B u v a b h hw ((add_le_add h1 h4).trans hc) hu hu0 hv0
      (by unfold A; linarith) (by unfold B; linarith) (by unfold B; linarith) hr hlo hh' hA
  · rw [add_comm (u*a)]
    exact primary B A v u b a h (by linarith only [hw]) (by linarith only [h2,h3,hc])
      (by linarith only [hu]) hv0 hu0 (by unfold B; linarith) (by unfold A; linarith)
      (by unfold A; linarith) (by linarith only [hr]) hlo (by linarith only [hh']) hB

private theorem reflected (x u a : ℝ) (h : |a-x| ≤ 1/2) :
    ∃ X A : ℝ, |X| = |x| ∧ A^2 = a^2 ∧ |A-X| ≤ 1/2 ∧ |u| * X=u*x ∧ |u| * A=u*a := by
  rcases le_total 0 u with hu | hu
  · exact ⟨x,a,rfl,rfl,h,by rw [abs_of_nonneg hu],by rw [abs_of_nonneg hu]⟩
  · exact ⟨-x,-a,abs_neg _,neg_sq _,by rwa [show -a- -x = -(a-x) by ring,abs_neg],
      by rw [abs_of_nonpos hu,neg_mul_neg], by rw [abs_of_nonpos hu,neg_mul_neg]⟩

/-- Any point of the square on the test circle bounds the supporting height
from above. No orientation, quadrant or tangency assumptions are needed. -/
theorem wallSupport (x y u v a b : ℝ) (hc : (|x| + 1/2)^2 + (|y| + 1/2)^2 ≤ 9/2)
    (hu : u^2+v^2 = 1) (ha : |a-x| ≤ 1/2) (hb : |b-y| ≤ 1/2)
    (hr : a^2+b^2 = 1+ Real.sqrt 2/2) (h : ℝ) (hlo : 896/1000 ≤ h)
    (hh : h ≤ u*x+v*y-(|u|+|v|)/2) :
    (h+1)^2 ≤ 2793/1000+(u*a+v*b)^2 := by
  obtain ⟨X,A,hX,hA,ha',hX',hA'⟩ := reflected x u a ha
  obtain ⟨Y,B,hY,hB,hb',hY',hB'⟩ := reflected y v b hb
  rw [← hA',← hB']
  exact normalSupport X Y |u| |v| A B (by rwa [hX,hY]) (by rwa [sq_abs,sq_abs])
    (abs_nonneg _) (abs_nonneg _) ha' hb' (by rwa [hA,hB]) h hlo (by rwa [hX',hY'])

end
end Twelve.TenArc
