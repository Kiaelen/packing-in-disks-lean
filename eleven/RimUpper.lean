module
public import RimLinear
public import PressureTariff
@[expose] public section

/-! ## An affine upper bound from the starting price of the reversed chain -/
namespace ElevenPilot.Pressure.Rim
open Real Twelve StarterPanel Ledger
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {o : Square} {x y v p a z : ℝ}

private theorem initial_bound (hx : 13/10 ≤ x)
    (hv : 0 ≤ v) (hu : v ≤ π/2) (hp : p ≤ support x (-y) v) :
    62/100*v + 15/100*v^2 + (y-12/100)*sin v ≤ x-1/2-p := by
  have hs := sin_nonneg_of_nonneg_of_le_pi hv (by linarith only [hu,pi_pos])
  have hc := cos_nonneg_of_mem_Icc (show v ∈ Set.Icc (-(π/2)) (π/2) from
    ⟨by linarith only [hv,pi_pos],hu⟩)
  have hv' : v ≤ 158/100 := by linarith only [hu,pi_lt_d4]
  have h₁ : 89/100*(v/2) ≤ sin (v/2) := by
    linarith only [sin_ge_sub_cube (show 0≤v/2 by positivity),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv hv' 2) hv,hv]
  have h₂ : 396/1000*v^2 ≤ 1-cos v := by
    have hh := sin_sq_eq_half_sub (v/2)
    rw [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)] at hh
    linarith only [hh,pow_le_pow_left₀ (by positivity) h₁ 2,sq_nonneg v]
  rw [support,abs_of_nonneg hs,abs_of_nonneg hc] at hp
  linarith only [h₂,hp,mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr (cos_le_one v)),
    sin_ge_sub_cube hv,mul_le_mul_of_nonneg_right hv' (sq_nonneg v),sq_nonneg v]

private theorem secondary (hx : 13/10 ≤ x) (hy : 12/100 ≤ y) (hxy : 17/10 ≤ x+y)
    (hv : 0 ≤ v) (hu : v ≤ π/2)
    (hp : 62/100*v + 15/100*v^2 + (y-12/100)*sin v ≤ x-1/2-p) :
    v+384/1000 ≤ 510/1000*(x-1/2)+1199/1000*(x-1/2-p) := by
  rcases le_total (1/2) v with h|h
  · have hs : 47/100 ≤ sin v := by
      have he := sin_le_sin_of_le_of_le_pi_div_two (by linarith only [pi_pos]) hu h
      linarith only [he,sin_ge_sub_cube (show (0:ℝ) ≤ 1/2 by norm_num)]
    linarith only [hxy,hp,hy,mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hy),
      sq_nonneg (v-71/100),hu,pi_lt_d4]
  · have hs : 95/100*v ≤ sin v := by
      linarith only [sin_ge_sub_cube hv,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv h 2) hv,hv]
    have he := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hy)
    rcases le_total (38/100) y with h₀|h₀
    · linarith only [hx,hp,he,hv,sq_nonneg v,mul_le_mul_of_nonneg_right h₀ hv]
    · linarith only [hxy,hp,he,hv,sq_nonneg v,hy,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr h₀)]

theorem reflected_bound (m : ℤ) (hx : 13/10 ≤ x) (hy : 12/100 ≤ y)
    (hY : y ≤ 77/100) (hxy : 17/10 ≤ x+y)
    (hl : -π ≤ v) (hu : v ≤ π/2) (hp : p ≤ support x (-y) v) :
    v+price ⟨100400,70400,22500,m⟩ p ≤ rate*(x-1/2) := by
  have h₁ : 1199/1000 ≤ tick 70400 := by
    norm_num [tick,turnUnit]; linarith only [pi_gt_d20]
  have h₂ : tick 70400 ≤ 1201/1000 := by
    norm_num [tick,turnUnit]; linarith only [pi_lt_d20]
  have h₃ : tick 22500 ≤ 384/1000 := by
    norm_num [tick,turnUnit]; linarith only [pi_lt_d20]
  have h₄ : 510/1000 ≤ rate-tick 70400 := by
    norm_num [rate,tick,turnUnit]; linarith only [pi_gt_d20]
  have he := mul_le_mul_of_nonneg_right h₄ (show 0 ≤ x-1/2 by linarith only [hx])
  change v+max (rate*p) (tick 70400*p+tick 22500) ≤ _
  rw [add_max,max_le_iff]
  rcases le_total 0 v with hv|hv
  · have h₀ := initial_bound hx hv hu hp
    have h₅ := mul_nonneg (sub_nonneg.mpr hy)
      (sin_nonneg_of_nonneg_of_le_pi hv (by linarith only [hu,pi_pos]))
    have h₆ : 0 ≤ x-1/2-p := by linarith only [h₀,h₅,hv,sq_nonneg v]
    constructor
    · linarith only [mul_le_mul_of_nonneg_right rate_bounds.1 h₆,h₀,h₅,hv,sq_nonneg v]
    · linarith only [secondary hx hy hxy hv hu h₀,he,h₃,mul_le_mul_of_nonneg_right h₁ h₆]
  · have hv' : 0 ≤ -v := by linarith only [hv]
    have hs : 0 ≤ -sin v := by
      rw [←sin_neg]
      exact sin_nonneg_of_nonneg_of_le_pi hv' (by linarith only [hl])
    have hs' := sin_le hv'
    rw [sin_neg] at hs'
    have hh : p ≤ x-1/2+27/100*(-v) := by
      unfold support at hp
      linarith only [hp,hs',le_abs_self (cos v),neg_le_abs (sin v),
        mul_le_mul_of_nonneg_left (cos_le_one v) (show 0 ≤ x-1/2 by linarith only [hx]),
        mul_le_mul_of_nonneg_right hY hs]
    constructor
    · linarith only [hv,mul_le_mul_of_nonneg_left hh rate_pos.le,mul_le_mul_of_nonneg_right
        rate_bounds.2 hv']
    · linarith only [hv,mul_le_mul_of_nonneg_left hh (show 0 ≤ tick 70400 by linarith only [h₁]),
        mul_le_mul_of_nonneg_right h₂ hv',he,h₃,hx]

theorem affine_upper {D T : Ledger} (hd : D.terms=⟨100400,70400,22500,D.terms.target⟩)
    (hn : Normalized o) (ho : ¬Inner o) (he : EndView D T o z true) (hw : Window o z true) :
    o.θ-z ≤ rate*(o.a-1/2)-tick 16480 := by
  obtain ⟨b,t,hl,hu,hi,hc⟩ := he.last
  have ho' : ¬Inner (mirror o) := by simpa [Inner,d2,mirror] using ho
  have h₁ := (abs_le.mp (angle_limit (norm_mirror hn) ho' hi (by linarith only [hl]))).1
  have h₂ : b-(mirror o).θ ≤ π/2 := by
    have a := (abs_le.mp (within (norm_mirror hn) ho' hi hl)).2
    have h₀ : ElevenOuter.beta (mirror o).a (mirror o).b ≤ 0 := by
      rw [ElevenOuter.beta,←arctan_zero]
      exact arctan_mono (div_nonpos_of_nonpos_of_nonneg
        (show (mirror o).b ≤ 0 by simp only [mirror]; linarith only [hw.2.2.1]) hn.large.le)
    unfold direction at a
    linarith only [a,h₀]
  have h₃ := reflected_bound D.terms.target hw.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1 h₁ h₂ hi.support
  rw [hd] at hc
  simp only [mirror] at h₃
  linarith only [h₃,hc]

end
end ElevenPilot.Pressure.Rim
