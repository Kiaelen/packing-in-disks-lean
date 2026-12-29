module
public import TurnArithmetic
@[expose] public section

namespace ElevenPilot.Turn
open Real
noncomputable section
set_option maxHeartbeats 1800000

private theorem cost_bound {z t w c s : ℤ} {u : ℝ}
    (hz : 0 ≤ (z:ℝ)) (hz' : (z:ℝ) ≤ 6570000000)
    (hc : |(c:ℝ)-D*cos u| ≤ 10)
    (hs : |(s:ℝ)-D*sin u| ≤ 10) (hsy : 0 ≤ sin u)
    (h : (-t-w)*scale+40*scale < z*(scale-c)+root (scale*scale-z*z)*s+half*(scale+c+s)) :
    -(t:ℝ)/D-w/D < z/D*(1-cos u)+√(1-((z:ℝ)/D)^2)*sin u+(1+cos u+sin u)/2 := by
  let m := root (scale*scale-z*z)
  have he : ((scale*scale-z*z:ℤ):ℝ)=(D*√(1-((z:ℝ)/D)^2))^2 := by
    rw [mul_pow,sq_sqrt (by unfold D; nlinarith only [hz,hz'])]
    unfold scale D
    push_cast
    ring
  have hm : (m:ℝ) ≤ D*√(1-((z:ℝ)/D)^2) :=
    (root_fit (by unfold D; positivity) he).1
  have hm' : |(m:ℝ)| ≤ D := by
    have h₁ : 0 ≤ (m:ℝ) := (root_bounds (v:=scale*scale-z*z) (by rw [he]; positivity)).1
    have h₂ : √(1-((z:ℝ)/D)^2) ≤ 1 :=
      sqrt_le_iff.mpr ⟨by norm_num,by linarith only [sq_nonneg ((z:ℝ)/D)]⟩
    rw [abs_of_nonneg h₁]
    exact hm.trans (mul_le_of_le_one_right (by norm_num [D]) h₂)
  have h₁ := (abs_le.mp (mul_bound (show |(z:ℝ)| ≤ D from
    (abs_of_nonneg hz).le.trans (by unfold D; linarith only [hz'])) hc)).1
  have h₂ := (abs_le.mp (mul_bound hm' hs)).2
  have h₃ := mul_le_mul_of_nonneg_right hm hsy
  have h₄ : (-(t:ℝ)-w)*D+40*D < z*(D-c)+m*(s:ℝ)+5000000000*(D+c+s) := by
    unfold D
    exact_mod_cast h
  have h₅ := (abs_le.mp hc).2
  have h₆ := (abs_le.mp hs).2
  unfold D at *
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

theorem negativeCheck_ok {t w : ℤ} {k : ℕ} (h : negativeCheck t w k = true)
    (ht : -11570000000 ≤ t) (hw : -11570000000 ≤ w) (hneg : t+w ≤ -scale)
    (hk : k ≤ 184320) : TurnBound rr ((t:ℝ)/D) ((w:ℝ)/D) (-(k:ℝ)*turnUnit) := by
  intro x y a g hxy hn _ ha hg ht' hw'
  let z := -(min t w)-half
  have hzt : -(z:ℝ)/D ≤ t/D+1/2 := by
    have hz : -z ≤ t+half := by unfold z half; omega
    have h₁ : -(z:ℝ) ≤ t+5000000000 := by exact_mod_cast hz
    unfold D; linarith only [h₁]
  have hzw : -(z:ℝ)/D ≤ w/D+1/2 := by
    have hz : -z ≤ w+half := by unfold z half; omega
    have h₁ : -(z:ℝ) ≤ w+5000000000 := by exact_mod_cast hz
    unfold D; linarith only [h₁]
  have hz : 0 ≤ (z:ℝ) := by
    exact_mod_cast (show 0 ≤ z by unfold z half; unfold scale at hneg; omega)
  have hz' : (z:ℝ) ≤ 6570000000 := by
    exact_mod_cast (show z ≤ 6570000000 by unfold z half; omega)
  have hu := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) turnUnit_pos.le
  have hc := turnCos_ok hk
  have hs := turnSin_ok hk
  rw [show (10:ℝ)^10=D by norm_num [D]] at hc hs
  have he := cost_bound (t:=t) (w:=w) hz hz' hc hs
    (sin_nonneg_of_nonneg_of_le_pi hu (turnUnit_le hk))
    (of_decide_eq_true h)
  rw [neg_mul]
  apply (reverse_turn (z:=(z:ℝ)/D) hxy hn ha hg ht' hw' _ _ _ _ hu _).le
  · unfold D; linarith only [hz]
  · unfold D; linarith only [hz']
  · simpa only [neg_div] using hzt
  · simpa only [neg_div] using hzw
  · simpa only [neg_div] using he

end
end ElevenPilot.Turn
