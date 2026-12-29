module
public import BadgeLean
@[expose] public section

/-! ## A linear tilt estimate and two one-sided angular budgets -/
namespace ElevenPilot.Badge
open Real Twelve ElevenOuter Pressure StarterPanel
noncomputable section
set_option maxHeartbeats 1800000

theorem linear_tilt {X v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 45/100)
    (hp : X ≤ (1157/1000-(cos v+sin v)/2)*cos v) :
    X+47/100*v ≤ 657/1000 := by
  have h₁ : 49/100*v^2 ≤ 1-cos v := by
    have h₂ := sin_sq_eq_half_sub (v/2)
    rw [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)] at h₂
    have h₃ : 495/1000*v ≤ sin (v/2) := by
      linarith only [sin_ge_sub_cube (show 0 ≤ v/2 by positivity),
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv hv' 2) hv,hv]
    linarith only [h₂,pow_le_pow_left₀ (show 0 ≤ 495/1000*v by positivity) h₃ 2,sq_nonneg v]
  have h₂ := sin_ge_sub_cube (show 0 ≤ 2*v by positivity)
  rw [sin_two_mul] at h₂
  have h₃ : v^3 ≤ 45/100*v^2 := by
    linarith only [mul_le_mul_of_nonneg_right hv' (sq_nonneg v)]
  rcases le_total v (4/10) with h|h
  · linarith only [hp,h₁,h₂,hv,mul_le_mul_of_nonneg_right h (sq_nonneg v),
      mul_le_mul_of_nonneg_right h hv,sq_nonneg (1-cos v)]
  · have h₄ : 78/1000 ≤ 1-cos v := by
      linarith only [h₁,pow_le_pow_left₀ (show (0:ℝ) ≤ 4/10 by norm_num) h 2]
    linarith only [hp,h₁,h₂,h₃,hv,mul_le_mul_of_nonneg_right hv' hv,
      mul_le_mul_of_nonneg_right h₄ (sub_nonneg.mpr (cos_le_one v))]

private theorem polynomial {X Y v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 45/100)
    (hp : X+47/100*v ≤ 657/1000) (hX : X ≤ 1/2) (hx : 45/100 ≤ X) :
    (12/100 ≤ Y → v+rate*((X+1/2)*(1-cos v)-(Y+1/2)*sin v) ≤
       85/1000+2*(1/2-X)) ∧
    (18/100 ≤ Y → v+rate*((X+1/2)*(1-cos v)-(Y+1/2)*sin v) ≤
       54/1000+2*(1/2-X)) := by
  have hs := sin_nonneg_of_nonneg_of_le_pi hv (by linarith only [hv',pi_gt_d20])
  have h₁ : rate*(X+1/2)*(1-cos v) ≤
      1712/1000*(1157/1000-47/100*v)*(v^2/2) := by
    apply mul_le_mul _ (by linarith only [one_sub_sq_div_two_le_cos (x:=v)])
      (sub_nonneg.mpr (cos_le_one v)) (by
        apply mul_nonneg (by norm_num)
        linarith only [hv'])
    exact mul_le_mul rate_bounds.2 (by linarith only [hp]) (by linarith only [hx]) (by norm_num)
  have h₂ : v^3 ≥ 27/100*v-54/1000 := by
    linarith only [mul_nonneg (sq_nonneg (v-3/10)) (show 0 ≤ v+6/10 by linarith only [hv])]
  have h₃ : v^2 ≤ 335/1000*v+(1/2-X) := by
    rcases le_total v (335/1000) with h|h
    · linarith only [hX,mul_le_mul_of_nonneg_right h hv]
    · linarith only [hp,h,mul_le_mul_of_nonneg_right hv' (sub_nonneg.mpr h)]
  constructor
  · intro hy
    have h₄ : 171/100*(62/100)*sin v ≤ rate*(Y+1/2)*sin v :=
      mul_le_mul_of_nonneg_right (mul_le_mul rate_bounds.1 (by linarith only [hy])
        (by norm_num) rate_pos.le) hs
    linarith only [h₁,h₂,h₃,h₄,hs,hv,hp,hX,sin_ge_sub_cube hv]
  · intro hy
    have h₄ : 171/100*(68/100)*sin v ≤ rate*(Y+1/2)*sin v :=
      mul_le_mul_of_nonneg_right (mul_le_mul rate_bounds.1 (by linarith only [hy])
        (by norm_num) rate_pos.le) hs
    linarith only [h₁,h₂,h₃,h₄,hs,hv,hp,hX,sin_ge_sub_cube hv]

variable {q t u : Square} {b c : Bool}

theorem Ridge.early (h : Ridge q t u b c) (hx : q.a ≤ 1/2)
    {E : ℝ} (hE : 85/1000 ≤ E ∧ 12/100 ≤ q.b ∨ 54/1000 ≤ E ∧ 18/100 ≤ q.b) :
    Lead (Ledger.price ⟨100400,70400,22500,167940⟩) (mirror (jump q 1))
      (rate*(q.a+1/2)-(E+2*(1/2-q.a))) := by
  intro o a r ho oo hf st hdir
  let g := mirror (jump q 1)
  have hy : 0 ≤ q.b := by rcases hE with hE|hE <;> linarith only [hE.2]
  have hE' : 0 ≤ E+2*(1/2-q.a) := by rcases hE with hE|hE <;> linarith only [hE.1,hx]
  change g.θ+_ ≤ _
  have hr : r=q.a*cos (a-g.θ)-q.b*sin (a-g.θ)+
      (|cos (a-g.θ)|+|sin (a-g.θ)|)/2 := by
    rw [st.left.symm,roof_eq]
    change q.a*cos (a-g.θ)+(-q.b)*sin (a-g.θ)+_ = _
    ring
  rcases le_total g.θ a with ha|ha
  · have hk := advance 167940 (show 1/5 ≤ q.a by linarith only [h.x]) hy
      (show q.a ≤ 658/1000 by linarith only [hx])
      (show q.b ≤ 658/1000 by linarith only [h.Y])
      (show q.a+q.b ≤ 11/10 by linarith only [hx,h.Y])
      (sub_nonneg.mpr ha) hr st.near st.far
    linarith only [hk,hE']
  let v := g.θ-a
  have hv : 0 ≤ v := sub_nonneg.mpr ha
  have hv₁ : v-beta q.a q.b ≤ direction o-a := by
    have hb : beta q.a (-q.b) = -beta q.a q.b := by
      simp only [beta,neg_div,arctan_neg]
    change g.θ+beta q.a (-q.b) ≤ direction o at hdir
    unfold v
    linarith only [hb,hdir]
  rw [show a-g.θ= -v by unfold v;ring,cos_neg,sin_neg,abs_neg] at hr
  have hr' : r=q.a*cos v+q.b*sin v+(|cos v|+|sin v|)/2 := by linarith only [hr]
  obtain ⟨hm,hp⟩ := tilt_projection h.x h.Y hv hr' ho oo hf st.enter st.near st.far hv₁
  have h₁ := polynomial (Y:=q.b) hv hm (linear_tilt hv hm hp) hx h.x
  have hn := sin_nonneg_of_nonneg_of_le_pi hv (by linarith only [hm,pi_gt_d20])
  have hc := cos_nonneg_of_mem_Icc (show v ∈ Set.Icc (-(π/2)) (π/2)
    from ⟨by linarith only [hv,pi_pos],by linarith only [hm,pi_gt_d20]⟩)
  rw [abs_of_nonneg hc,abs_of_nonneg hn] at hr'
  have h₂ := congrArg (fun z => rate*z) hr'
  have h₃ := (price_bounds 167940 st.near st.far).1
  have h₄ : v=g.θ-a := rfl
  rcases hE with hE|hE
  · linarith only [hE.1,h₁.1 hE.2,h₂,h₃,h₄]
  · linarith only [hE.1,h₁.2 hE.2,h₂,h₃,h₄]

end
end ElevenPilot.Badge
