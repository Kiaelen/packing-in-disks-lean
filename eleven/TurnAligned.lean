module
public import TurnWall
public import TurnRotate
@[expose] public section

/-! ## The finite alternatives at an extremal turn -/
namespace ElevenPilot.Turn
open Real ElevenOuter Filter Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 2048

private theorem tax_sum {R t w x y α γ : ℝ} (l : Level R t w)
    (h : Allowed R t w x y α γ) (hy : 0 ≤ y) : 0 < tax α + tax (-γ) := by
  have ht := h.2.2.2.2.2.1
  have hw := h.2.2.2.2.2.2
  rw [← support_neg_neg x (-y) γ,neg_neg] at hw
  have hxy : y ≤ x := (le_abs_self _).trans h.1
  by_contra! he
  have z := mul_nonpos_of_nonneg_of_nonpos (hy.trans hxy) he
  unfold support at ht hw
  linarith only [z,ht,hw,l.pos,tax_min α,tax_min (-γ),
    dot_tax hy hxy α,dot_tax hy hxy (-γ)]

private theorem select_eps {A B : ℝ} (h : (0 ≤ A ∧ 0 ≤ B) ∨ (A ≤ 0 ∧ B ≤ 0))
    {P : ℝ → Prop} (f : ∀ᶠ e in 𝓝 (0:ℝ), P e) :
    ∃ e, P e ∧ 0 ≤ sin e*A ∧ 0 ≤ sin e*B ∧ 0 < 1-cos e := by
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
  · obtain ⟨e,he,pe,he'⟩ := (f.and (eventually_lt_nhds pi_pos)).exists_gt
    have hs := (sin_pos_of_pos_of_lt_pi he he').le
    have hc := cos_lt_cos_of_nonneg_of_le_pi le_rfl he'.le he
    rw [cos_zero] at hc
    exact ⟨e,pe,mul_nonneg hs ha,mul_nonneg hs hb,sub_pos.mpr hc⟩
  · obtain ⟨e,he,pe,he'⟩ := (f.and (eventually_gt_nhds (neg_neg_of_pos pi_pos))).exists_lt
    have hs := (sin_neg_of_neg_of_neg_pi_lt he he').le
    have hc := cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (show -e ≤ π by linarith only [he']) (neg_pos.mpr he)
    rw [cos_zero,cos_neg] at hc
    exact ⟨e,pe,mul_nonneg_of_nonpos_of_nonpos hs ha,mul_nonneg_of_nonpos_of_nonpos hs hb,sub_pos.mpr hc⟩

private theorem aligned_pos {R t w x y α γ : ℝ} (l : Level R t w)
    (h : Allowed R t w x y α γ) (b : Best R t w x y α γ) (hy : 0 < y) :
    cos α = 0 ∨ sin α = 0 ∨ cos γ = 0 ∨ sin γ = 0 := by
  by_contra! hfalse
  obtain ⟨ca,sa,cg,sg⟩ := hfalse
  have cg' : cos (-γ) ≠ 0 := by rwa [cos_neg]
  have sg' : sin (-γ) ≠ 0 := by simpa using sg
  let p := x+1/2
  let q := y+1/2
  have hpq : p^2+q^2=R^2 := by
    simpa only [abs_of_pos hy] using wall l h b
  have hq : 1/2 ≤ q := by unfold q; linarith only [hy]
  have hqp : q ≤ p := by
    exact add_le_add_left ((le_abs_self y).trans h.1) _
  have hp : 39/25 ≤ p := by nlinarith only [hq,hqp,hpq,l.rl]
  have hp' : p ≤ 1107/500 := by nlinarith only [hpq,l.rh,l.rl,sq_nonneg q]
  have ht := h.2.2.2.2.2.1
  have hw := h.2.2.2.2.2.2
  have hta : -1157/1000 ≤ support (p-1/2) (q-1/2) α := by
    simpa only [p,q,add_sub_cancel_right] using l.tl.trans ht
  have ha := (h.ranges l).1
  have hg := (h.ranges l).2.1
  obtain ⟨k,hk,hk',hs⟩ := common_slope hp hq hqp ha
    (show |(-γ)| < π by rwa [abs_neg]) (by linarith only [b.nonneg l h]) hta sg'
  let X := fun e => rx p q (driftAngle k e)-1/2
  let Y := fun e => ry p q (driftAngle k e)-1/2
  have fx : ∀ᶠ e in 𝓝 (0:ℝ), 1 < X e :=
    continuousAt_const.eventually_lt (f:=fun _ => 1) (g:=X)
      (by unfold X rx driftAngle; fun_prop)
      (by simp [X,rx,driftAngle]; linarith only [hp])
  have fy : ∀ᶠ e in 𝓝 (0:ℝ), 0 < Y e :=
    continuousAt_const.eventually_lt (f:=fun _ => 0) (g:=Y)
      (by unfold Y ry driftAngle; fun_prop)
      (by simpa [Y,ry,driftAngle,q] using hy)
  have fa : ∀ᶠ e in 𝓝 (0:ℝ), |α+e| < π :=
    ContinuousAt.eventually_lt (f:=fun e => |α+e|) (g:=fun _ => π)
      (by fun_prop) continuousAt_const (by simpa using ha)
  have fg : ∀ᶠ e in 𝓝 (0:ℝ), |γ-e| < π :=
    ContinuousAt.eventually_lt (f:=fun e => |γ-e|) (g:=fun _ => π)
      (by fun_prop) continuousAt_const (by simpa using hg)
  have hq' : 0 ≤ q := by linarith only [hq]
  have f := shift_gain hp' hq' hqp ca sa hk hk'
  have g := shift_gain hp' hq' hqp cg' sg' hk hk'
  obtain ⟨e,⟨hx',hy',ha',hg',f',g'⟩,h₁,h₂,h₃⟩ :=
    select_eps hs (fx.and (fy.and (fa.and (fg.and (f.and g)))))
  have h₄ : support x y α+(1-cos e)*tax α/100 ≤ support (X e) (Y e) (α+e) := by
    simpa only [X,Y,p,q,add_sub_cancel_right] using f' h₁
  have h₅ : support x (-y) γ+(1-cos e)*tax (-γ)/100 ≤ support (X e) (-Y e) (γ-e) := by
    rw [← support_neg_neg x (-y) γ,neg_neg,← support_neg_neg (X e) (-Y e) (γ-e),neg_neg,
      show -(γ-e) = -γ+e by ring]
    simpa only [X,Y,p,q,add_sub_cancel_right] using g' h₂
  have h₆ : t ≤ support (X e) (Y e) (α+e) := by
    linarith only [ht,h₄,mul_nonneg h₃.le (tax_nonneg α)]
  have h₇ : w ≤ support (X e) (-Y e) (γ-e) := by
    linarith only [hw,h₅,mul_nonneg h₃.le (tax_nonneg (-γ))]
  have bb : Best R t w x y (α+e) (γ-e) := by
    intro i j u v z
    linarith only [b z]
  apply no_slack l ha'.le hg'.le bb (by linarith only [hx']) (by linarith only [hx',hy'])
    _ _ h₆ h₇
  · linarith only [ht,hw,h₄,h₅,mul_pos h₃ (tax_sum l h hy.le)]
  · nlinarith only [hx',sq_nonneg (Y e)]
  · rw [abs_of_pos hy']
    unfold X Y
    rw [sub_add_cancel,sub_add_cancel,norm_eq,hpq]

theorem aligned {R t w x y α γ : ℝ} (l : Level R t w)
    (h : Allowed R t w x y α γ) (b : Best R t w x y α γ) :
    y = 0 ∨ cos α = 0 ∨ sin α = 0 ∨ cos γ = 0 ∨ sin γ = 0 := by
  rcases lt_trichotomy 0 y with h'|h'|h'
  · exact .inr (aligned_pos l h b h')
  · exact .inl h'.symm
  · rcases aligned_pos l.flip h.flip b.flip (neg_pos.mpr h') with ca|sa|cg|sg
    · exact .inr (.inr (.inr (.inl ca)))
    · exact .inr (.inr (.inr (.inr sa)))
    · exact .inr (.inl cg)
    · exact .inr (.inr (.inl sg))

end
end ElevenPilot.Turn
