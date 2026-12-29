module
public import TurnWitness
@[expose] public section

/-! A supporting line parallel to an edge leaves just two
linear forms in the cosine and sine of the span. -/
namespace ElevenPilot.Turn
open Real ElevenOuter
noncomputable section
set_option maxHeartbeats 1600000

theorem axis_forms {x y a g R t w : ℝ} (hR : (x+1/2)^2+(|y|+1/2)^2 = R^2)
    (hx : 0 ≤ x) (hs : 0 ≤ a+g) (hs' : a+g ≤ π)
    (ha : cos a = 0 ∨ sin a = 0) (ht : support x y a = t)
    (hw : support x (-y) g = w) :
    ∃ v : ℝ, 0 ≤ v ∧ (|t+1/2|+1/2)^2+v^2=R^2 ∧
      w ≤ t*cos (a+g)+(v-1)*sin (a+g) ∧
      w ≤ (t+1)*cos (a+g)+(v-1)*sin (a+g) := by
  have hu := sin_sq_add_cos_sq a
  have htax : |cos a|+|sin a|=1 := by
    rcases ha with h|h <;> rw [h,abs_zero] <;>
      nlinarith only [hu,h,sq_abs (sin a),sq_abs (cos a),abs_nonneg (sin a),abs_nonneg (cos a)]
  let j := x*sin a-y*cos a
  have h : x*cos a+y*sin a=t+1/2 := by
    unfold support at ht
    rw [htax] at ht
    linarith only [ht]
  have hbox : (|t+1/2|+1/2)^2+(|j|+1/2)^2=R^2 := by
    rw [← h]
    unfold j
    rcases ha with c|s
    · have hz : |sin a| = 1 := by simpa [c] using htax
      simp only [c,mul_zero,zero_add,sub_zero,abs_mul,hz,mul_one,abs_of_nonneg hx]
      linarith only [hR]
    · have hz : |cos a| = 1 := by simpa [s] using htax
      simpa only [s,mul_zero,add_zero,zero_sub,abs_neg,abs_mul,hz,mul_one,abs_of_nonneg hx] using hR
  have hsng := sin_nonneg_of_nonneg_of_le_pi hs hs'
  have he : |cos g|+|sin g|=|cos (a+g)|+sin (a+g) := by
    rw [← abs_of_nonneg hsng,cos_add,sin_add]
    rcases ha with c|s
    · have hz : |sin a| = 1 := by simpa [c] using htax
      simp only [c,zero_mul,zero_sub,zero_add,abs_mul,abs_neg,hz,one_mul,add_comm]
    · have hz : |cos a| = 1 := by simpa [s] using htax
      simp only [s,zero_mul,sub_zero,zero_add,abs_mul,hz,one_mul]
  have hp : x*cos g+ -y*sin g = (t+1/2)*cos (a+g)+j*sin (a+g) := by
    unfold j
    rw [← h,cos_add,sin_add]
    linear_combination -(x*cos g-y*sin g)*hu
  unfold support at hw
  rw [he,hp] at hw
  have hj := mul_le_mul_of_nonneg_right (le_abs_self j) hsng
  exact ⟨|j|+1/2,by positivity,hbox,by linarith only [hw,hj,le_abs_self (cos (a+g))],
    by linarith only [hw,hj,neg_le_abs (cos (a+g))]⟩

private theorem chord {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ π) (h : u ≤ v) :
    sin u*(1+cos v) ≤ sin v*(1+cos u) := by
  have hc := cos_le_cos_of_nonneg_of_le_pi hu hv h
  have h₁ := sin_nonneg_of_nonneg_of_le_pi hu (h.trans hv)
  have h₂ := sin_nonneg_of_nonneg_of_le_pi (hu.trans h) hv
  have h₃ : 0 ≤ 1+cos v := by linarith only [neg_one_le_cos v]
  have h₄ : 0 ≤ 1+cos u := by linarith only [h₃,hc]
  apply le_of_sq_le_sq _ (mul_nonneg h₂ h₄)
  have e : (sin v*(1+cos u))^2-(sin u*(1+cos v))^2 =
      (2*(cos u-cos v))*(1+cos u)*(1+cos v) := by
    linear_combination (1+cos u)^2*sin_sq_add_cos_sq v-(1+cos v)^2*sin_sq_add_cos_sq u
  have h₅ := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (sub_nonneg.mpr hc)) h₄) h₃
  linarith only [h₅,e]

/-- Test the boundary and, according to the curvature in the
horizontal projection, either the far endpoint or the slope. -/
theorem span_bound {a b w u v : ℝ} (hu : 0 ≤ u) (hv : v < π)
    (he : a*cos u+b*sin u ≤ w)
    (h : (b ≤ 0 ∧ -a ≤ w) ∨ (0 ≤ b ∧ 0 < a*sin u-b*cos u))
    (hs : w < a*cos v+b*sin v) : v ≤ u := by
  by_contra! hlt
  have hc := cos_le_cos_of_nonneg_of_le_pi hu hv.le hlt.le
  rcases h with ⟨hb,hw⟩|⟨hb,hd⟩
  · have hu' : 0 < 1+cos u := by
      have z := cos_lt_cos_of_nonneg_of_le_pi hu le_rfl (hlt.trans hv)
      rw [cos_pi] at z
      linarith only [z]
    have hv' : 0 ≤ 1+cos v := by linarith only [neg_one_le_cos v]
    linarith only [mul_lt_mul_of_pos_right hs hu',
      mul_le_mul_of_nonneg_right he hv',
      mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hc),
      mul_le_mul_of_nonpos_right (chord hu hv.le hlt.le) hb]
  · have hu' : 0 < u := by
      rcases hu.eq_or_lt with hu'|h'
      · rw [←hu',cos_zero,sin_zero] at hd
        linarith only [hb,hd]
      · exact h'
    have hu'' := sin_pos_of_pos_of_lt_pi hu' (hlt.trans hv)
    have hm := cos_le_one (v-u)
    rw [cos_sub] at hm
    linarith only [mul_lt_mul_of_pos_right hs hu'',
      mul_le_mul_of_nonneg_right he hu''.le,
      mul_nonneg hd.le (sub_nonneg.mpr hc),
      mul_le_mul_of_nonneg_left hm hb,
      congrArg (fun x => b*x) (sin_sq_add_cos_sq u)]

theorem span_ball {a b w u v : ℝ} (hw : 0 ≤ w) (hd : a*a+b*b ≤ w*w)
    (hs : w < a*cos v+b*sin v) : v ≤ u := by
  have h := pow_lt_pow_left₀ hs hw (by decide : (2:ℕ) ≠ 0)
  have e : (a*cos v+b*sin v)^2+(a*sin v-b*cos v)^2=a*a+b*b := by
    linear_combination (a^2+b^2)*sin_sq_add_cos_sq v
  exfalso
  linarith only [h,e,hd,sq_nonneg (a*sin v-b*cos v)]

end
end ElevenPilot.Turn
