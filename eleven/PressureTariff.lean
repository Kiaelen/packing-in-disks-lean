module
public import PressureGrid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
@[expose] public section

/-! ## An angular price minimized at an axis -/
namespace ElevenPilot.Pressure
open Real
noncomputable section
set_option maxHeartbeats 1200000

def rate : ℝ := tick 100400

theorem rate_bounds : 171/100 ≤ rate ∧ rate ≤ 1712/1000 := by
  unfold rate tick turnUnit
  push_cast
  constructor
  · linarith only [pi_gt_d20]
  · linarith only [pi_lt_d20]

theorem rate_pos : 0 < rate := by linarith only [rate_bounds.1]

theorem price_bounds (p : ℤ) {h : ℝ} (hl : -1/2 < h) (hu : h ≤ 1157/1000) :
    rate*h ≤ Ledger.price ⟨100400,70400,22500,p⟩ h ∧
    6/5*h+381/1000 ≤ Ledger.price ⟨100400,70400,22500,p⟩ h := by
  refine ⟨le_max_left _ _, le_trans ?_ (le_max_right _ _)⟩
  change _ ≤ tick 70400*h+tick 22500
  have h₁ : 1199/1000 ≤ tick 70400 := by unfold tick turnUnit; push_cast; linarith only [pi_gt_d20]
  have h₂ : tick 70400 ≤ 1201/1000 := by unfold tick turnUnit; push_cast; linarith only [pi_lt_d20]
  have h₃ : 383/1000 ≤ tick 22500 := by unfold tick turnUnit; push_cast; linarith only [pi_gt_d20]
  rcases le_total 0 h with h₀|h₀
  · linarith only [hu,h₃,mul_le_mul_of_nonneg_right h₁ h₀]
  · linarith only [hl,h₃,mul_le_mul_of_nonpos_right h₂ h₀]

private theorem small_forward {X Y v h : ℝ}
    (hX : X ≤ 658/1000) (hY : Y ≤ 658/1000)
    (hv : 0 ≤ v) (hv' : v ≤ 73/100)
    (ht : h = X*cos v-Y*sin v+(|cos v|+|sin v|)/2) :
    rate*(X+1/2) ≤ v+rate*h := by
  have hs := sin_nonneg_of_nonneg_of_le_pi hv (by linarith only [hv',pi_gt_d20])
  have hc := le_abs_self (cos v)
  have h₁ : X+1/2-h ≤ 581/1000*v := by
    linarith only [ht,hc,hv,le_abs_self (sin v),
      mul_le_mul_of_nonneg_right hY hs,sin_le hv,
      mul_le_mul_of_nonneg_right hX (sub_nonneg.mpr (cos_le_one v)),
      one_sub_sq_div_two_le_cos (x:=v),mul_le_mul_of_nonneg_right hv' hv]
  linarith only [hv,mul_le_mul_of_nonneg_left h₁ rate_pos.le,
    mul_le_mul_of_nonneg_right rate_bounds.2 hv]

private theorem middle_forward {X Y v h : ℝ}
    (hx : 1/5 ≤ X) (hX : X ≤ 658/1000) (hs : X+Y ≤ 11/10)
    (hv : 73/100 ≤ v) (hv' : v ≤ π/2)
    (ht : h = X*cos v-Y*sin v+(|cos v|+|sin v|)/2) :
    rate*(X+1/2) ≤ v+6/5*h+381/1000 := by
  let u := π/2-v
  have u₀ : 0 ≤ u := by unfold u; linarith only [hv']
  have u₁ : u ≤ 841/1000 := by unfold u; linarith only [hv,pi_lt_d20]
  have h₁ : 88/100*u ≤ cos v := by
    have e := sin_ge_sub_cube u₀
    rw [show sin u=cos v by unfold u; rw [sin_pi_div_two_sub]] at e
    have hu := pow_le_pow_left₀ u₀ u₁ 2
    linarith only [u₀,e,mul_le_mul_of_nonneg_right hu u₀]
  have h₂ : 64/100 ≤ sin v := by
    have ht₁ := sin_le_sin_of_le_of_le_pi_div_two (by linarith only [pi_pos]) hv' hv
    linarith only [ht₁,sin_ge_sub_cube (show (0:ℝ) ≤ 73/100 by norm_num)]
  have h₃ : X+1/2-1121/1000 ≤ (1/2-Y)*sin v := by
    linarith only [
      mul_le_mul_of_nonneg_right hs (show 0 ≤ sin v by linarith only [h₂]),
      mul_le_mul_of_nonneg_right hX (sub_nonneg.mpr (sin_le_one v)), h₂]
  let H := X+1/2
  have hn : 0 ≤ H := by unfold H; linarith only [hx]
  have h₄ : 88/100*H*u+H-1121/1000 ≤ h := by
    have hm := mul_le_mul_of_nonneg_left h₁ hn
    unfold H at *
    linarith only [hm,h₃,ht,le_abs_self (cos v),le_abs_self (sin v)]
  have h₅ : rate*H ≤ 1712/1000*H := mul_le_mul_of_nonneg_right rate_bounds.2 hn
  have h₆ : u+v = π/2 := by unfold u; ring
  have h₇ : 7/10 ≤ H := by unfold H; linarith only [hx]
  have h₈ : H ≤ 1158/1000 := by unfold H; linarith only [hX]
  change rate*H ≤ _
  rcases le_total 1 (1056/1000*H) with hm|hm
  · linarith only [h₄,h₅,h₆,h₈,pi_gt_d20,mul_le_mul_of_nonneg_right hm u₀]
  · linarith only [h₄,h₅,h₆,h₇,pi_gt_d20,mul_le_mul_of_nonneg_right u₁ (sub_nonneg.mpr hm)]

private theorem far_forward {X Y v h : ℝ}
    (hx : 1/5 ≤ X) (hy : 0 ≤ Y) (hX : X ≤ 658/1000) (hs : X+Y ≤ 11/10)
    (hv : π/2 ≤ v)
    (ht : h = X*cos v-Y*sin v+(|cos v|+|sin v|)/2) :
    rate*(X+1/2) ≤ v+6/5*h+381/1000 := by
  have h₁ := abs_cos_sub_cos_le v (π/2)
  rw [cos_pi_div_two,sub_zero,abs_of_nonneg (sub_nonneg.mpr hv)] at h₁
  have h₂ : X+1/2-11/10-658/1000*(v-π/2) ≤ h := by
    linarith only [ht,hs,tax_min v,
      mul_le_mul_of_nonneg_left (abs_le.mp h₁).1 (show 0 ≤ X by linarith only [hx]),
      mul_le_mul_of_nonneg_right hX (sub_nonneg.mpr hv),mul_le_of_le_one_right hy (sin_le_one v)]
  linarith only [h₂,hX,hv,pi_gt_d20,mul_le_mul_of_nonneg_right rate_bounds.2
    (show 0 ≤ X+1/2 by linarith only [hx])]

theorem advance (p : ℤ) {X Y v h : ℝ}
    (hx : 1/5 ≤ X) (hy : 0 ≤ Y) (hX : X ≤ 658/1000) (hY : Y ≤ 658/1000)
    (hs : X+Y ≤ 11/10) (hv : 0 ≤ v)
    (ht : h = X*cos v-Y*sin v+(|cos v|+|sin v|)/2)
    (hl : -1/2 < h) (hu : h ≤ 1157/1000) :
    rate*(X+1/2) ≤ v+Ledger.price ⟨100400,70400,22500,p⟩ h := by
  obtain ⟨h₁,h₂⟩ := price_bounds p hl hu
  rcases le_total v (73/100) with hv'|hv'
  · exact (small_forward hX hY hv hv' ht).trans (add_le_add_right h₁ v)
  rcases le_total v (π/2) with hv''|hv''
  · linarith only [middle_forward hx hX hs hv' hv'' ht,h₂]
  · linarith only [far_forward hx hy hX hs hv'' ht,h₂]

theorem twice_sin {v : ℝ} (hl : 0 ≤ v) (hu : v < π/2) :
    v*(1+cos v) ≤ 2*sin v := by
  have a : 0 ≤ v/2 := by positivity
  have b : v/2 < π/2 := by linarith only [hu,pi_pos]
  have c := cos_pos_of_mem_Ioo (show v/2 ∈ Set.Ioo (-(π/2)) (π/2)
    from ⟨by linarith only [a,pi_pos],b⟩)
  have h := le_tan a b
  rw [tan_eq_sin_div_cos,le_div_iff₀ c] at h
  have h₁ := cos_two_mul (v/2)
  have h₂ := sin_two_mul (v/2)
  rw [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)] at h₁ h₂
  rw [h₁,h₂]
  linarith only [mul_le_mul_of_nonneg_right h c.le]

theorem early {v : ℝ} (hl : 0 ≤ v) (hu : v < π/4) :
    2*(1-cos v) ≤ sin v-v*(cos v-sin v) := by
  have hs := sin_nonneg_of_nonneg_of_le_pi hl (by linarith only [hu,pi_pos])
  have hc := cos_pos_of_mem_Ioo (show v ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith only [hl,pi_pos],by linarith only [hu,pi_pos]⟩)
  have hd : 0 < cos v-sin v := by
    have h := sin_pos_of_pos_of_lt_pi (show 0 < π/4-v by linarith)
      (by linarith only [hl,pi_pos])
    rw [sin_sub,cos_pi_div_four,sin_pi_div_four] at h
    exact (mul_pos_iff_of_pos_right (show 0 < √2/2 by positivity)).mp (by linarith only [h])
  have h₁ := twice_sin hl (by linarith only [hu,pi_pos])
  apply (mul_le_mul_iff_left₀ (show 0 < 1+cos v by linarith only [hc])).mp
  linarith only [mul_le_mul_of_nonneg_right h₁ hd.le,sin_sq_add_cos_sq v,
    mul_nonneg hs (sub_nonneg.mpr (cos_le_one v))]

def Retreat (X Y : ℝ) : Prop := ∀ v : ℝ, 0 ≤ v → v < π/4 →
    (X+1/2)*cos v+(Y+1/2)*sin v ≤ 1157/1000 →
    v ≤ rate*((X+1/2)*cos v+(Y+1/2)*sin v-(X+1/2))

theorem retreat {X Y : ℝ} (hs : 3/4 ≤ X+Y) : Retreat X Y := by
  intro v hl hu ht
  have hv : 0 < cos v-sin v := by
    have h := sin_pos_of_pos_of_lt_pi (show 0 < π/4-v by linarith)
      (by linarith only [hl,pi_pos])
    rw [sin_sub,cos_pi_div_four,sin_pi_div_four] at h
    exact (mul_pos_iff_of_pos_right (show 0 < √2/2 by positivity)).mp (by linarith only [h])
  have h₁ := early hl hu
  have h₂ := sin_nonneg_of_nonneg_of_le_pi hl (by linarith only [hu,pi_pos])
  have h₃ : 593/1000*v ≤ (X+1/2)*cos v+(Y+1/2)*sin v-(X+1/2) := by
    apply (mul_le_mul_iff_left₀ hv).mp
    linarith only [h₁,mul_le_mul_of_nonneg_right hs h₂,cos_le_one v,
      mul_le_mul_of_nonneg_right ht (show 0 ≤ 1-cos v+sin v by linarith only [h₂,cos_le_one v])]
  linarith only [mul_le_mul_of_nonneg_left h₃ rate_pos.le,
    mul_le_mul_of_nonneg_right rate_bounds.1 hl,hl]

end
end ElevenPilot.Pressure
