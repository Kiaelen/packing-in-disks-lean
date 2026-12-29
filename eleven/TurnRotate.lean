module
public import TurnSlope
@[expose] public section

namespace ElevenPilot.Turn
open Real Filter Topology
noncomputable section
set_option maxHeartbeats 1800000

def tax (a : ℝ) : ℝ := max (cos a) 0 + max (sin a) 0
def driftAngle (k e : ℝ) := e-arcsin (k*sin e)
def rx (p q d : ℝ) := p*cos d-q*sin d
def ry (p q d : ℝ) := p*sin d+q*cos d

theorem norm_eq (p q d : ℝ) : rx p q d ^ 2 + ry p q d ^ 2 = p^2+q^2 := by
  unfold rx ry
  linear_combination (p^2+q^2)*sin_sq_add_cos_sq d

theorem support_tax (p q a : ℝ) :
    support (p-1/2) (q-1/2) a = p*cos a+q*sin a-tax a := by
  have cm (z : ℝ) : max z 0 = (z+|z|)/2 := by
    rcases le_total 0 z with h|h
    · rw [max_eq_left h,abs_of_nonneg h]; ring
    · rw [max_eq_right h,abs_of_nonpos h]; ring
  unfold support tax
  rw [cm,cm]
  ring

theorem tax_nonneg (a : ℝ) : 0 ≤ tax a :=
  add_nonneg (le_max_right _ _) (le_max_right _ _)

theorem dot_tax {p q : ℝ} (hq : 0 ≤ q) (hp : q ≤ p) (a : ℝ) :
    p*cos a+q*sin a ≤ p*tax a := by
  unfold tax
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (hq.trans hp))
    ((mul_le_mul_of_nonneg_left (le_max_left _ _) hq).trans
      (mul_le_mul_of_nonneg_right hp (le_max_right _ _)))

private theorem max_shift {v u : ℝ} (f : ℝ → ℝ) (hc : ContinuousAt f 0)
    (hf : f 0 = v) (hv : v ≠ 0) (h : ∀ e, f e = v*cos e+u*sin e) :
    ∀ᶠ e in 𝓝 (0:ℝ), max (f e) 0 = max v 0 * cos e + (if 0 < v then u else 0)*sin e := by
  rcases lt_or_gt_of_ne hv with ha|ha
  · have z : ∀ᶠ e in 𝓝 (0:ℝ), f e < 0 := hc.eventually_lt continuousAt_const (by rwa [hf])
    filter_upwards [z] with e he
    rw [max_eq_right he.le,max_eq_right ha.le,ite_eq_right (not_lt.mpr ha.le)]
    ring
  · have z : ∀ᶠ e in 𝓝 (0:ℝ), 0 < f e := continuousAt_const.eventually_lt hc (by rwa [hf])
    filter_upwards [z] with e he
    rw [max_eq_left he.le,max_eq_left ha.le,ite_eq_left ha,h]

private theorem tax_shift {a : ℝ} (hc : cos a ≠ 0) (hs : sin a ≠ 0) :
    ∀ᶠ e in 𝓝 (0:ℝ), tax (a+e) = tax a * cos e - drift a * sin e := by
  have c := max_shift (u:=-sin a) (fun e => cos (a+e))
    (by fun_prop) (by simp) hc (by intro e; rw [cos_add]; ring)
  have s := max_shift (u:=cos a) (fun e => sin (a+e))
    (by fun_prop) (by simp) hs (by intro e; rw [sin_add])
  filter_upwards [c,s] with e he hf
  unfold tax drift
  rw [he,hf]
  split <;> split <;> ring

private theorem shift_dot (p q a e d : ℝ) :
    rx p q (e-d)*cos (a+e)+ry p q (e-d)*sin (a+e) =
      cos d*(p*cos a+q*sin a)-sin d*(p*sin a-q*cos a) := by
  have h : rx p q (e-d)*cos (a+e)+ry p q (e-d)*sin (a+e) =
      p*cos ((a+e)-(e-d))+q*sin ((a+e)-(e-d)) := by
    rw [cos_sub (a+e),sin_sub (a+e)]
    unfold rx ry
    ring
  rw [h,show a+e-(e-d)=a+d by ring,cos_add,sin_add]
  ring

private theorem shift_cos {k e : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 2/3) (he : 0 ≤ cos e) :
    sin (arcsin (k*sin e)) = k*sin e ∧
      1-cos (arcsin (k*sin e)) ≤ 4/9*(1-cos e) := by
  have h₁ := mul_le_mul_of_nonneg_left (neg_one_le_sin e) hk
  have h₂ := mul_le_mul_of_nonneg_left (sin_le_one e) hk
  have h := sin_arcsin (x:=k*sin e) (by linarith only [h₁,hk']) (by linarith only [h₂,hk'])
  refine ⟨h,?_⟩
  let d := arcsin (k*sin e)
  have cd : 0 ≤ cos d := by unfold d; rw [cos_arcsin]; positivity
  have hd := sin_sq_add_cos_sq d
  rw [show sin d = k*sin e from h] at hd
  have hs : (k*sin e)^2 ≤ 4/9*(sin e)^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hk,hk']) (sq_nonneg _)
  have hc : cos e ≤ cos d := by nlinarith only [hd,hs,sin_sq_add_cos_sq e,he,cd,sq_nonneg (sin e)]
  apply (mul_le_mul_iff_right₀ (show 0 < 1+cos e by linarith only [he])).mp
  change (1+cos e)*(1-cos d) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr (cos_le_one d)),
    hd,hs,sin_sq_add_cos_sq e]

theorem shift_gain {p q a k : ℝ} (hp : p ≤ 1107/500) (hq : 0 ≤ q)
    (hqp : q ≤ p) (ha : cos a ≠ 0) (hb : sin a ≠ 0) (hk : 0 ≤ k) (hk' : k ≤ 2/3) :
    ∀ᶠ e in 𝓝 (0:ℝ), 0 ≤ sin e*slope p q k a →
      support (p-1/2) (q-1/2) a+(1-cos e)*tax a/100 ≤
      support (rx p q (driftAngle k e)-1/2) (ry p q (driftAngle k e)-1/2) (a+e) := by
  have cg : ∀ᶠ e in 𝓝 (0:ℝ), 0 < cos e :=
    continuousAt_const.eventually_lt continuous_cos.continuousAt (by simp)
  filter_upwards [tax_shift ha hb,cg] with e he hc hdiff
  obtain ⟨hs,hcos⟩ := shift_cos hk hk' hc.le
  rw [support_tax,support_tax,driftAngle,shift_dot,he,hs]
  have hq' := mul_le_mul_of_nonneg_right hp (tax_nonneg a)
  have h₁ := mul_le_mul_of_nonneg_left ((dot_tax hq hqp a).trans hq')
    (sub_nonneg.mpr (cos_le_one (arcsin (k*sin e))))
  have h₂ := mul_le_mul_of_nonneg_right hcos (tax_nonneg a)
  have h₃ := mul_nonneg (sub_nonneg.mpr (cos_le_one e)) (tax_nonneg a)
  unfold slope at hdiff
  linarith only [h₁,h₂,h₃,hdiff]

end
end ElevenPilot.Turn
