module
public import RimBox
@[expose] public section

/-! ## An affine angular lower bound at the seventh outer square -/
namespace ElevenPilot.Pressure.Rim
open Real Twelve StarterPanel Ledger
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {D T : Ledger} {A : ArrayRates} {o : Square} {t z a : ℝ} {i : ℕ}

private theorem orient_scale (u : ℤ) :
    tick (if u<0 then 48700 else 48690)*level u ≤ 83/100*level u := by
  split
  · next h =>
    apply mul_le_mul_of_nonpos_right
    · norm_num [tick,turnUnit]
      linarith only [pi_gt_d20]
    · exact (level_mono h.le).trans (by norm_num [level])
  · next h =>
    apply mul_le_mul_of_nonneg_right
    · norm_num [tick,turnUnit]
      linarith only [pi_lt_d20]
    · exact le_trans (by norm_num [level]) (level_mono (not_lt.mp h))

theorem measured (ha : A.valid D T=true) (hd : D.verify=true)
    (hi : D.frame.Fits t i) (ht : |t| ≤ 1157/1000) (hs : active D T i true)
    (hc : tick (output (T.leaf i) true true)+phase R (-t) ≤ z) :
    -2/5 ≤ t ∧ t ≤ 27/100 ∧ tick 175980 ≤ z+83/100*(t+1024705/10000000) := by
  let v := A.leaf D i
  let u := v.lo+10247050
  let c := if u<0 then (48700:ℤ) else 48690
  have hh := (leaf_valid ha hi.1).2
  change decide (167840 < output (T.leaf i) true true+(D.leaf (D.frame.rev i)).e+joint D i ∨
    -40000000 ≤ v.lo ∧ -27000000 ≤ (D.leaf i).neg ∧
    175980*100000000 ≤ v.plus*100000000+c*u)=true at hh
  rw [decide_eq_true_eq] at hh
  obtain ⟨hl,hn,h⟩ := hh.resolve_left (not_lt.mpr hs)
  have h₀ := (forward ha hd hi ht hs hc).1
  have h₁ := (level_mono hl).trans h₀.lower
  have h₂ := (level_mono hn).trans (facts hd ht hi).2.1
  norm_num [level] at h₁ h₂
  refine ⟨by linarith only [h₁],by linarith only [h₂],?_⟩
  have h₃ : tick v.plus ≤ z := h₀.cost
  have h₄ : level u ≤ t+1024705/10000000 := by
    have he : level v.lo ≤ t := h₀.lower
    unfold level u at *
    push_cast
    linarith only [he]
  have h₅ := mul_le_mul_of_nonneg_right (Int.cast_le (R:=ℝ) |>.mpr h) turnUnit_pos.le
  push_cast at h₅
  have h₆ : tick 175980 ≤ tick v.plus + tick c*level u := by
    unfold tick level
    push_cast
    linarith only [h₅]
  linarith only [h₃,h₄,h₆,show tick c*level u ≤ 83/100*level u from orient_scale u]

private theorem tangent_bound {x : ℝ} (h : 0 ≤ x) (hu : x ≤ π/2) :
    113/100*sin x+38/100*(1-cos x) ≤ 6/5*x := by
  have h₁ := sin_sq_eq_half_sub (x/2)
  rw [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)] at h₁
  have h₂ := pow_le_pow_left₀ (sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ x/2 by positivity)
    (by linarith only [hu,pi_pos])) (sin_le (show 0 ≤ x/2 by positivity)) 2
  have h₃ : sin x^2+(1-cos x)^2 ≤ x^2 := by
    linarith only [h₁,h₂,sin_sq_add_cos_sq x]
  suffices hh : (113/100*sin x+38/100*(1-cos x))^2 ≤ (6/5*x)^2 by
    by_contra! he
    exact hh.not_gt (pow_lt_pow_left₀ he (by positivity) (by decide))
  linarith only [h₃,sq_nonneg x,sq_nonneg (38/100*sin x-113/100*(1-cos x))]

theorem within (hn : Normalized o) (ho : ¬Inner o) (hi : Incoming o a t)
    (ht : -1/2<t) : |a-direction o| ≤ π/2 := by
  obtain ⟨d,hd,_,hp⟩ := normalized_depth hn ho
  by_contra! h
  have he := cos_le_cos_of_nonneg_of_le_pi (by positivity) hi.lift h.le
  rw [cos_pi_div_two,cos_abs] at he
  linarith only [ht,hi.support,hp a,mul_nonpos_of_nonneg_of_nonpos
    (by linarith only [hd] : 0 ≤ d) he]

private theorem raised {x y v : ℝ} (hx : 13/10 ≤ x) (hy : 12/100 ≤ y)
    (hv : 0 ≤ v) (hu : v ≤ π/4) :
    v+83/100*support x y (π/2+v) ≤ 83/100*(y-1/2) := by
  have hs := sin_nonneg_of_nonneg_of_le_pi hv (by linarith only [hu,pi_pos])
  have hc := cos_nonneg_of_mem_Icc (show v ∈ Set.Icc (-(π/2)) (π/2) from
    ⟨by linarith only [hv,pi_pos],by linarith only [hu,pi_pos]⟩)
  have hv' : v ≤ 79/100 := by linarith only [hu,pi_lt_d4]
  have h₁ : 89/100*v ≤ sin v := by
    linarith only [sin_ge_sub_cube hv,mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hv hv' 2) hv,hv]
  have h₂ : 1-cos v ≤ 4/10*v := by
    linarith only [one_sub_sq_div_two_le_cos (x:=v),mul_le_mul_of_nonneg_right hv' hv,hv]
  rw [add_comm (π/2) v,support,cos_add_pi_div_two,sin_add_pi_div_two,abs_neg,
    abs_of_nonneg hs,abs_of_nonneg hc]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hx hs,
    mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr (cos_le_one v)),hv]

private theorem dipped {x y v : ℝ} (hx : x ≤ 163/100) (hy : 12/100 ≤ y)
    (hv : 0 ≤ v) (hu : v ≤ π/2) :
    -v+83/100*support x y (π/2-v) ≤ 83/100*(y-1/2) := by
  have hs := sin_nonneg_of_nonneg_of_le_pi hv (by linarith only [hu,pi_pos])
  have hc := cos_nonneg_of_mem_Icc (show v ∈ Set.Icc (-(π/2)) (π/2) from
    ⟨by linarith only [hv,pi_pos],hu⟩)
  rw [support,cos_pi_div_two_sub,sin_pi_div_two_sub,abs_of_nonneg hs,abs_of_nonneg hc]
  linarith only [tangent_bound hv hu,mul_le_mul_of_nonneg_right hx hs,
    mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr (cos_le_one v)),hv]

theorem nominal (hn : Normalized o) (ho : ¬Inner o)
    (hx : 13/10 ≤ o.a) (hX : o.a ≤ 163/100) (hy : 12/100 ≤ o.b)
    (hi : Incoming o a t) (ht : -2/5 ≤ t) (hu : t ≤ 27/100) :
    (a-o.θ)-π/2+83/100*t ≤ 83/100*(o.b-1/2) := by
  have h₁ := hi.support
  unfold floorHeight at h₁
  have h₂ := (abs_le.mp (within hn ho hi (by linarith only [ht]))).2
  unfold direction at h₂
  rcases le_total (π/2) (a-o.θ) with hv|hv
  · have h₃ := raised hx hy (sub_nonneg.mpr hv)
      (by linarith only [h₂,(beta_limit hn).2] : a-o.θ-π/2 ≤ π/4)
    rw [add_sub_cancel] at h₃
    linarith only [h₁,h₃]
  rcases le_total 0 (a-o.θ) with hv'|hv'
  · have h₃ := dipped hX hy (sub_nonneg.mpr hv) (by linarith only [hv'])
    rw [sub_sub_cancel] at h₃
    linarith only [h₁,h₃]
  · linarith only [hv',hu,hy,pi_gt_d4]

theorem affine_lower (ha : A.valid D T=true) (hd : D.verify=true)
    (hn : Normalized o) (ho : ¬Inner o) (he : EndView D T o z true) (hw : Window o z true) :
    tick 83820 ≤ o.θ-z+83/100*(o.b-3975295/10000000) := by
  obtain ⟨i,a,t,hi,ht,hr,hs,hc⟩ := he.first
  obtain ⟨hl,hu,h₀⟩ := measured ha hd hi ht hs hc
  have h₁ := nominal hn ho hw.1 hw.2.1 hw.2.2.1 hr hl hu
  norm_num [tick,turnUnit] at h₀ ⊢
  linarith only [h₀,h₁]

end
end ElevenPilot.Pressure.Rim
