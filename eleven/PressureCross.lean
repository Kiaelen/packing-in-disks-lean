module
public import PressureGrid
public import ElevenArm
@[expose] public section

/-! ## A separating normal cannot precede the nominal axis by 45 degrees

In the nominal frame the relevant inner center has coordinates
(X,-Y). If v is the clockwise deviation of a normal, p and k are its
longitudinal and transverse coordinates. The identities
X+Y=p(cos v+sin v)+k(sin v-cos v) and the sharp wall swing inequality
exclude all large clockwise deviations when X+Y is at least 3/4.
-/
namespace ElevenPilot.Pressure
open Real Twelve ElevenOuter StarterPanel
noncomputable section
set_option maxHeartbeats 1400000

private theorem offset {o : Square} {a h e : ℝ}
    (ho : Normalized o) (oo : ¬Inner o) (hf : o.far ≤ R^2)
    (hi : Incoming o a h) (hl : -1/2 < h) (hu : h ≤ 1157/1000)
    (he : 0 ≤ e) (he' : e ≤ direction o-a) :
    ∃ y : ℝ, 0 ≤ y ∧ (h+1)^2+(y+1/2)^2 ≤ (1107/500)^2 ∧
      h+1/2 ≤ 1657/1000*cos e ∧ (h+1/2)*sin e ≤ y*cos e := by
  obtain ⟨d,hd,hx,hy,hs⟩ := radial_center ho.folded (le_of_not_gt oo)
  have hd' : d ≤ 1657/1000 := by
    have hr : d ≤ o.a+|o.b| := by
      nlinarith only [hd,hs,sq_abs o.b,mul_nonneg ho.large.le (abs_nonneg o.b),ho.large,abs_nonneg o.b]
    nlinarith only [hs,ho.wall,hr,sq_abs o.b,hd]
  let b := a-o.θ
  let v := direction o-a
  have hcos : d*cos v=cos b*o.a+sin b*o.b := by
    rw [show v=beta o.a o.b-b by unfold v b direction; ring,cos_sub]
    linear_combination cos b * hx + sin b * hy
  have hsin : d*sin v=cos b*o.b-sin b*o.a := by
    rw [show v=beta o.a o.b-b by unfold v b direction; ring,sin_sub]
    linear_combination cos b * hy - sin b * hx
  have hu' : h ≤ 6/5 := by linarith only [hu]
  have hn : cos b^2+sin b^2=1 := by rw [add_comm,sin_sq_add_cos_sq]
  have hw : (|o.a|+1/2)^2+(|o.b|+1/2)^2 ≤ R^2 := hf
  have hp : h ≤ cos b*o.a+sin b*o.b-(|cos b|+|sin b|)/2 := by
    have ht : h ≤ o.a*cos b+o.b*sin b-(|cos b|+|sin b|)/2 := hi.support
    linarith only [ht]
  have ia := swing hn hw hp hl hu'
  have ib := swing_wall hn hw hp hl hu'
  let y := √(R^2-(h+1)^2)-1/2
  have hy' : (y+1/2)^2=R^2-(h+1)^2 := by
    unfold y
    rw [sub_add_cancel,sq_sqrt (by linarith only [ib])]
  have hy₀ : 0 ≤ y := by
    have hy₁ : 0 ≤ y+1/2 := by unfold y; rw [sub_add_cancel]; positivity
    nlinarith only [hy',hy₁,ib]
  have e₀ : e ≤ v := he'
  have e₁ : v ≤ π/2 := by
    have hv := StarterPanel.arm_sound ho oo hf hi hl (t := -50000000)
      (by push_cast; linarith only [hl]) (k := 2880) (by decide)
    rw [quarter] at hv
    unfold v
    linarith only [(abs_le.mp hv).1]
  have e₂ := cos_le_cos_of_nonneg_of_le_pi he (by linarith only [e₁,pi_pos]) e₀
  have e₃ := sin_le_sin_of_le_of_le_pi_div_two (by linarith only [he,pi_pos]) e₁ e₀
  have e₄ := cos_nonneg_of_mem_Icc (show v ∈ Set.Icc (-(π/2)) (π/2) from
    ⟨by linarith only [he,e₀,pi_pos],e₁⟩)
  refine ⟨y,hy₀,?_,?_,?_⟩
  · unfold R at hy'
    linarith only [hy']
  · linarith only [hcos,hp,tax_min b,mul_le_mul_of_nonneg_right hd' e₄,e₂]
  · rw [← hsin,← hcos] at ia
    change _ ≤ y*_ at ia
    have ht : (h+1/2)*sin v ≤ y*cos v := by
      apply (mul_le_mul_iff_right₀ (show 0 < d by linarith only [hd])).mp
      linarith only [ia,mul_le_mul_of_nonneg_left (le_abs_self (d*sin v))
        (show 0 ≤ h+1/2 by linarith only [hl])]
    exact le_trans (mul_le_mul_of_nonneg_left e₃ (by linarith only [hl]))
      (ht.trans (mul_le_mul_of_nonneg_left e₂ hy₀))

private theorem cross_cap {h p k y : ℝ}
    (hp : p+1/2 ≤ h) (hu : h ≤ 1157/1000) (hl : 4/5 ≤ h)
    (hy : 0 ≤ y) (hw : (h+1)^2+(y+1/2)^2 ≤ (1107/500)^2)
    (hp₀ : 0 ≤ p) (hs : (h+1/2)*k ≤ y*p) :
    k ≤ p ∧ k ≤ 2/5*y := by
  have hy' : y ≤ h+1/2 := by nlinarith only [hl,hy,hw]
  have hr : k ≤ p := by
    apply (mul_le_mul_iff_right₀ (show 0 < h+1/2 by linarith only [hl])).mp
    exact hs.trans (mul_le_mul_of_nonneg_right hy' hp₀)
  have h₁ : k ≤ 2/5*y := by
    apply (mul_le_mul_iff_right₀ (show 0 < h+1/2 by linarith only [hl])).mp
    linarith only [hs,mul_le_mul_of_nonneg_left
      (show p ≤ 2/5*(h+1/2) by linarith only [hu,hp]) hy]
  exact ⟨hr,h₁⟩

private theorem cross_cut {h p k y X Y c : ℝ}
    (hp : p+1/2 ≤ h) (hu : h ≤ 1157/1000) (hl : 4/5 ≤ h)
    (hy : 0 ≤ y) (hw : (h+1)^2+(y+1/2)^2 ≤ (1107/500)^2)
    (hk : 0 ≤ k) (hp₀ : 0 ≤ p) (hs : (h+1/2)*k ≤ y*p)
    (ht : 7/10 ≤ X+Y ∨ 27/40 ≤ X+Y ∧ 3/10 ≤ X)
    (hm : X+Y ≤ h^2/2+k) (hn : X+Y ≤ h^2/2+k*(1-c)) (hx : X ≤ p*c+k)
    (hr : k ≤ 2/5*y) : False := by
  rcases ht with ht | ⟨ht, hX⟩
  · linarith only [ht,hm,hr,hw,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu),
      sq_nonneg (h+1-20499575/10000000),sq_nonneg (y+1/2-838/1000)]
  rcases le_total h (51/50) with he|he
  · have h₁ : k ≤ 344/1000*y := by
      apply (mul_le_mul_iff_right₀ (show 0 < h+1/2 by linarith only [hl])).mp
      linarith only [hs,mul_le_mul_of_nonneg_left
        (show p ≤ 344/1000*(h+1/2) by linarith only [he,hp]) hy]
    linarith only [ht,hm,h₁,hw,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr he),
      sq_nonneg (h+1-20748/10000),sq_nonneg (y+1/2-78432/100000)]
  have hy' : y ≤ 41/100 := by nlinarith only [hw,hy,he]
  have hc : 1/5 ≤ c := by
    by_contra! hh
    linarith only [hr,hy',hx,hX,mul_le_mul_of_nonneg_left hh.le hp₀,hp,hu]
  linarith only [ht,hn,hr,mul_le_mul_of_nonneg_left hc hk,hw,
    mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hu),
    sq_nonneg (h+1-2122575/1000000),sq_nonneg (y+1/2-624/1000)]

theorem clockwise {X Y B d v a h : ℝ} {o : Square}
    (hd : 0 ≤ d) (hx : d*cos B=X) (hy : d*sin B=Y)
    (hb : 0 ≤ B) (hb' : B ≤ π/2)
    (hs : 7/10 ≤ X+Y ∨ 27/40 ≤ X+Y ∧ 3/10 ≤ X)
    (ht : h = X*cos v+Y*sin v+(|cos v|+|sin v|)/2)
    (ho : Normalized o) (oo : ¬Inner o) (hf : o.far ≤ R^2)
    (hi : Incoming o a h) (hl : -1/2 < h) (hu : h ≤ 1157/1000)
    (ha : v-B ≤ direction o-a) : v < π/4 := by
  by_contra! hv
  have hs' : 27/40 ≤ X+Y := hs.elim (by intro h; linarith only [h]) And.left
  have hd' : 47/100 ≤ d := by
    have hsq : X^2+Y^2=d^2 := by
      rw [←hx,←hy]
      linear_combination d^2*sin_sq_add_cos_sq B
    nlinarith only [hs',hsq,hd,sq_nonneg (X-Y)]
  have h₀ := StarterPanel.arm_sound ho oo hf hi hl (t := -50000000)
    (by push_cast; linarith only [hl]) (k := 2880) (by decide)
  rw [quarter] at h₀
  have h₁ : v-B ≤ π/2 := by linarith only [ha,(abs_le.mp h₀).1]
  have hv' : v ≤ π := by linarith only [h₁,hb']
  have hsin := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ v by linarith [pi_pos]) hv'
  have hcs : cos v ≤ sin v := by
    have h₂ := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ v-π/4 by linarith)
      (by linarith [pi_pos])
    rw [sin_sub,cos_pi_div_four,sin_pi_div_four] at h₂
    exact (mul_le_mul_iff_left₀ (show 0 < √2/2 by positivity)).mp (by linarith only [h₂])
  let p := X*cos v+Y*sin v
  let k := X*sin v-Y*cos v
  have hpr : p=d*cos (v-B) := by rw [cos_sub]; unfold p; linear_combination -cos v*hx-sin v*hy
  have hkr : k=d*sin (v-B) := by rw [sin_sub]; unfold k; linear_combination -sin v*hx+cos v*hy
  have he : X+Y=p*(cos v+sin v)+k*(sin v-cos v) := by
    unfold p k
    linear_combination -(X+Y)*sin_sq_add_cos_sq v
  have hp : p+1/2 ≤ h := by unfold p; linarith only [ht,tax_min v]
  have hp' : p*(cos v+sin v) ≤ h^2/2 := by
    rcases le_total 0 (cos v+sin v) with hm|hm
    · have hn : p+(cos v+sin v)/2 ≤ h := by
        unfold p; linarith only [ht,le_abs_self (cos v),le_abs_self (sin v)]
      linarith only [mul_le_mul_of_nonneg_right hn hm,sq_nonneg (h-(cos v+sin v))]
    · have hn : 0 ≤ p := by
        rw [hpr]
        exact mul_nonneg hd (cos_nonneg_of_mem_Icc
          ⟨by linarith only [hv,hb',pi_pos],h₁⟩)
      exact (mul_nonpos_of_nonneg_of_nonpos hn hm).trans (by positivity)
  have hk : 0 < k := by
    by_contra! hh
    nlinarith only [hp',he,hs',hl,hu,mul_nonpos_of_nonpos_of_nonneg hh (sub_nonneg.mpr hcs)]
  have hg : 0 ≤ v-B := by
    by_contra! hc
    have h₂ := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ -(v-B) by linarith)
      (by linarith only [hv,hb',pi_pos])
    rw [sin_neg,neg_nonneg] at h₂
    exact hk.not_ge (hkr.trans_le (mul_nonpos_of_nonneg_of_nonpos hd h₂))
  obtain ⟨y,hy',hw,hj,hi'⟩ := offset ho oo hf hi hl hu hg ha
  have hm : 4/5 ≤ h := by
    linarith only [hp,hpr,hj,mul_le_mul_of_nonneg_right hd'
      (cos_nonneg_of_mem_Icc ⟨by linarith only [hg,pi_pos],h₁⟩)]
  have hn : (h+1/2)*k ≤ y*p := by
    rw [hkr,hpr]
    linarith only [mul_le_mul_of_nonneg_left hi' hd]
  have hp₀ : 0 ≤ p := by
    rw [hpr]
    exact mul_nonneg hd (cos_nonneg_of_mem_Icc ⟨by linarith only [hg,pi_pos],h₁⟩)
  obtain ⟨hkp,hcap⟩ := cross_cap hp hu hm hy' hw hp₀ hn
  refine cross_cut (c:=cos v) hp hu hm hy' hw hk.le hp₀ hn hs ?_ ?_ ?_ hcap
  · rcases le_total 0 (cos v) with hc|hc
    · linarith only [he,hp',mul_le_mul_of_nonneg_left
        (show sin v-cos v ≤ 1 by linarith only [hc,sin_le_one v]) hk.le]
    · linarith only [he,hp,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hkp) hc,
        mul_le_of_le_one_right (show 0 ≤ p+k by linarith only [hkp,hk]) (sin_le_one v),sq_nonneg (h-1)]
  · linarith only [he,hp',mul_le_of_le_one_right hk.le (sin_le_one v)]
  · have hX : X=p*cos v+k*sin v := by
      unfold p k
      linear_combination -X*sin_sq_add_cos_sq v
    linarith only [hX,mul_le_of_le_one_right hk.le (sin_le_one v)]

end
end ElevenPilot.Pressure
