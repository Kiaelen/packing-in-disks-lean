module
public import PressureTariff
public import PressureCross
@[expose] public section

/-! ## The two nominal starting normals in the folded inner frame -/
namespace ElevenPilot.Pressure
open Real Twelve ElevenOuter StarterPanel
noncomputable section
set_option maxHeartbeats 1300000

private theorem polar {x y : ℝ} (hx : 0 < x) :
    ∃ d : ℝ, 0 ≤ d ∧ d*cos (beta x y) = x ∧ d*sin (beta x y) = y := by
  have hc : 0 < cos (beta x y) := cos_arctan_pos _
  refine ⟨x/cos (beta x y),(div_pos hx hc).le,div_mul_cancel₀ _ hc.ne',?_⟩
  rw [show x/cos (beta x y)*sin (beta x y) = x*tan (beta x y) by
    rw [tan_eq_sin_div_cos]; ring,beta,tan_arctan,mul_div_cancel₀ _ hx.ne']

theorem lead (p : ℤ) {q : Square} {X Y B d n : ℝ}
    (hx : 1/5 ≤ X) (hy : 0 ≤ Y) (hX : X ≤ 658/1000) (hY : Y ≤ 658/1000)
    (hl : 7/10 ≤ X+Y ∨ 27/40 ≤ X+Y ∧ 3/10 ≤ X) (hu : X+Y ≤ 11/10)
    (hd : 0 ≤ d) (he : d*cos B=X) (he' : d*sin B=Y)
    (hb : 0 ≤ B) (hb' : B ≤ π/2) (hn : direction q = q.θ+n-B)
    (ht : ∀ a : ℝ, roofHeight q a =
      X*cos (a-(q.θ+n))-Y*sin (a-(q.θ+n))+(|cos (a-(q.θ+n))|+|sin (a-(q.θ+n))|)/2)
    (hh : Retreat X Y) :
    Lead (Ledger.price ⟨100400,70400,22500,p⟩) q (n+rate*(X+1/2)) := by
  intro o a h ho oo hf hi hdir
  have hv := hi.left.symm.trans (ht a)
  rcases le_total (q.θ+n) a with ha|ha
  · have z := advance p hx hy hX hY hu (sub_nonneg.mpr ha) hv hi.near hi.far
    linarith only [z]
  let v := q.θ+n-a
  have hv₀ : 0 ≤ v := sub_nonneg.mpr ha
  rw [show a-(q.θ+n) = -v by unfold v; ring,cos_neg,sin_neg,abs_neg] at hv
  have ht₁ : h=X*cos v+Y*sin v+(|cos v|+|sin v|)/2 := by linarith only [hv]
  have hv' := clockwise hd he he' hb hb' hl ht₁ ho oo hf hi.enter hi.near hi.far
    (by unfold v; linarith only [hn,hdir])
  have hc := cos_nonneg_of_mem_Icc (show v ∈ Set.Icc (-(π/2)) (π/2) from
    ⟨by linarith only [hv₀,pi_pos],by linarith only [hv',pi_pos]⟩)
  have hs := sin_nonneg_of_nonneg_of_le_pi hv₀ (by linarith only [hv',pi_pos])
  rw [abs_of_nonneg hc,abs_of_nonneg hs] at ht₁
  have ht₂ : (X+1/2)*cos v+(Y+1/2)*sin v=h := by linarith only [ht₁]
  have hz := hh v hv₀ hv' (ht₂.trans_le hi.far)
  rw [ht₂] at hz
  unfold v at hz
  linarith only [hz,(price_bounds p hi.near hi.far).1]

theorem lead_zero_of (p : ℤ) {q : Square}
    (hx : 1/5 ≤ q.a) (hy : 9/100 ≤ -q.b) (hX : q.a ≤ 658/1000) (hY : -q.b ≤ 658/1000)
    (hl : 7/10 ≤ q.a-q.b ∨ 27/40 ≤ q.a-q.b ∧ 3/10 ≤ q.a) (hu : q.a-q.b ≤ 11/10)
    (hh : Retreat q.a (-q.b)) :
    Lead (Ledger.price ⟨100400,70400,22500,p⟩) q (rate*(q.a+1/2)) := by
  have hx' : 0 < q.a := by linarith only [hx]
  have hy' : 0 ≤ -q.b := by linarith only [hy]
  obtain ⟨d,hd,he,he'⟩ := polar (y:=q.b) hx'
  have hb : beta q.a q.b ≤ 0 := by
    rw [beta,←arctan_zero]
    exact arctan_mono (div_nonpos_of_nonpos_of_nonneg (by linarith only [hy]) hx'.le)
  have hb' : -(π/2) < beta q.a q.b := neg_pi_div_two_lt_arctan _
  rw [←zero_add (rate*_)]
  refine @lead p q q.a (-q.b) (-beta q.a q.b) d 0 hx hy' hX hY (by simpa only [sub_eq_add_neg] using hl)
    (by simpa only [sub_eq_add_neg] using hu)
    hd (by rwa [cos_neg]) (by rwa [sin_neg,mul_neg,neg_inj])
    (by linarith only [hb]) (by linarith only [hb']) ?_ ?_ hh
  · unfold direction; ring
  · intro a; rw [roof_eq,add_zero]; ring

theorem lead_quarter_of (p : ℤ) {q : Square}
    (hx : 1/5 ≤ q.b) (hy : 9/100 ≤ q.a) (hX : q.b ≤ 658/1000) (hY : q.a ≤ 658/1000)
    (hl : 7/10 ≤ q.a+q.b ∨ 27/40 ≤ q.a+q.b ∧ 3/10 ≤ q.b) (hu : q.a+q.b ≤ 11/10)
    (hh : Retreat q.b q.a) :
    Lead (Ledger.price ⟨100400,70400,22500,p⟩) q (π/2+rate*(q.b+1/2)) := by
  have ha' : 0 < q.a := by linarith only [hy]
  obtain ⟨d,hd,he,he'⟩ := polar (y:=q.b) ha'
  have hb : 0 ≤ beta q.a q.b := by
    rw [beta,←arctan_zero]
    exact arctan_mono (div_nonneg (by linarith only [hx]) ha'.le)
  have hb' : beta q.a q.b < π/2 := arctan_lt_pi_div_two _
  refine @lead p q q.b q.a (π/2-beta q.a q.b) d (π/2) hx ha'.le hX hY
    (by rwa [add_comm q.b q.a]) (by rwa [add_comm q.b q.a])
    hd (by rwa [cos_pi_div_two_sub]) (by rwa [sin_pi_div_two_sub])
    (by linarith only [hb']) (by linarith only [hb]) ?_ ?_ hh
  · unfold direction; ring
  · intro a; rw [roof_eq,←sub_sub,cos_sub_pi_div_two,sin_sub_pi_div_two,abs_neg]; ring

theorem lead_zero (p : ℤ) {q : Square}
    (hx : 1/5 ≤ q.a) (hy : 9/100 ≤ -q.b) (hX : q.a ≤ 658/1000) (hY : -q.b ≤ 658/1000)
    (hl : 3/4 ≤ q.a-q.b) (hu : q.a-q.b ≤ 11/10) :
    Lead (Ledger.price ⟨100400,70400,22500,p⟩) q (rate*(q.a+1/2)) :=
  lead_zero_of p hx hy hX hY (.inl (by linarith only [hl])) hu (retreat (by linarith only [hl]))

theorem lead_quarter (p : ℤ) {q : Square}
    (hx : 1/5 ≤ q.b) (hy : 9/100 ≤ q.a) (hX : q.b ≤ 658/1000) (hY : q.a ≤ 658/1000)
    (hl : 3/4 ≤ q.a+q.b) (hu : q.a+q.b ≤ 11/10) :
    Lead (Ledger.price ⟨100400,70400,22500,p⟩) q (π/2+rate*(q.b+1/2)) :=
  lead_quarter_of p hx hy hX hY (.inl (by linarith only [hl])) hu (retreat (by linarith only [hl]))

end
end ElevenPilot.Pressure
