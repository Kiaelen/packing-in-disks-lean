module
public import PulseTracks
import all PressureLead
@[expose] public section

/-! ## A second tariff toward the pivot for B at least one half -/
namespace ElevenPilot.Badge.Pulse
open Real Twelve Pressure StarterPanel ElevenOuter
noncomputable section
set_option maxHeartbeats 2000000

private theorem clockwise_gain {X Y v h : ℝ}
    (hx : 3/10 ≤ X) (hy : 1/2 ≤ Y) (hs : X+Y ≤ 11/10)
    (hv : 0 ≤ v) (hv' : v ≤ π/4)
    (hh : (X+1/2)*cos v+(Y+1/2)*sin v=h) (hu : h ≤ 1157/1000) :
    v + tick 80400*(X+1/2) ≤ tick 80400*h := by
  have hc := cos_nonneg_of_mem_Icc (show v ∈ Set.Icc (-(π/2)) (π/2)
    from ⟨by linarith only [hv,pi_pos],by linarith only [hv',pi_pos]⟩)
  have hn := sin_nonneg_of_nonneg_of_le_pi hv (by linarith only [hv',pi_pos])
  have hm : 8/10*cos v + sin v ≤ 1157/1000 := by
    linarith only [hh,hu,mul_le_mul_of_nonneg_right hx hc,mul_le_mul_of_nonneg_right hy hn]
  have hl : v ≤ 46/100 := by
    by_contra! ht
    have h₀ := sin_le_sin_of_le_of_le_pi_div_two
      (by linarith only [pi_pos] : -(π/2) ≤ (46:ℝ)/100)
      (by linarith only [hv',pi_pos]) ht.le
    have h₁ := cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr hv')
      (show π/4-46/100 ≤ π by linarith only [pi_pos])
      (show π/4-v ≤ π/4-46/100 by linarith only [ht])
    rw [cos_sub,cos_sub,sin_pi_div_four,cos_pi_div_four] at h₁
    have h₂ : cos (46/100)+sin (46/100) ≤ cos v+sin v :=
      le_of_mul_le_mul_left (a:=√2/2) (by linarith only [h₁]) (by positivity)
    linarith only [hm,h₀,h₂,one_sub_sq_div_two_le_cos (x:=46/100),
      sin_ge_sub_cube (by norm_num : (0:ℝ) ≤ 46/100)]
  have ha : 964/1000*v ≤ sin v := by
    linarith only [sin_ge_sub_cube hv,hv,mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hv hl 2) hv]
  have hb := sub_nonneg.mpr (cos_le_one v)
  have h₁ : 73/100*v ≤ h-(X+1/2) := by
    rcases le_total v (4/10) with hp|hp
    · linarith only [hh,ha,hv,one_sub_sq_div_two_le_cos (x:=v),
        mul_le_mul_of_nonneg_right hy hn,mul_le_mul_of_nonneg_right hp hv,
        mul_le_mul_of_nonneg_right (show X ≤ 6/10 by linarith only [hs,hy]) hb]
    · have hb' : 89/100 ≤ cos v := by
        linarith only [one_sub_sq_div_two_le_cos (x:=v),pow_le_pow_left₀ hv hl 2]
      have h₂ : X ≤ 4/10 := by
        linarith only [hh,hu,ha,hp,mul_le_mul_of_nonneg_right hy hn,
          mul_le_mul_of_nonneg_left hb' (show 0 ≤ X+1/2 by linarith only [hx])]
      linarith only [hh,ha,hv,one_sub_sq_div_two_le_cos (x:=v),
        mul_le_mul_of_nonneg_right hy hn,mul_le_mul_of_nonneg_right hl hv,
        mul_le_mul_of_nonneg_right h₂ hb]
  have hd : 137/100 ≤ tick 80400 := by unfold tick turnUnit;push_cast;linarith only [pi_gt_d20]
  linarith only [hv,mul_le_mul_of_nonneg_right hd (show 0 ≤ h-(X+1/2) by linarith only [hv,h₁]),h₁]

private theorem tilt_lead {q : Square} {X Y B d n : ℝ}
    (hx : 3/10 ≤ X) (hy : 1/2 ≤ Y) (hX : X ≤ 658/1000) (hY : Y ≤ 658/1000)
    (hs : X+Y ≤ 11/10) (hd : 0 ≤ d) (he : d*cos B=X) (he' : d*sin B=Y)
    (hb : 0 ≤ B) (hb' : B ≤ π/2) (hn : direction q = q.θ+n-B)
    (ht : ∀ a : ℝ, roofHeight q a =
      X*cos (a-(q.θ+n))-Y*sin (a-(q.θ+n))+(|cos (a-(q.θ+n))|+|sin (a-(q.θ+n))|)/2) :
    Lead (Ledger.price Rail.tilt) q (n+tick 80400*(X+1/2)) := by
  intro o a h ho oo hf hi hdir
  have hv := hi.left.symm.trans (ht a)
  have hh : tick 80400*h ≤ Ledger.price Rail.tilt h := le_max_left _ _
  rcases le_total (q.θ+n) a with ha|ha
  · rcases le_total (X+1/2) h with hh'|hh'
    · linarith only [hh,ha,mul_le_mul_of_nonneg_left hh' (show 0 ≤ tick 80400 by
        have h₀ := tick_mono (show (0:ℤ) ≤ 80400 by decide)
        simpa only [tick,Int.cast_zero,zero_mul] using h₀)]
    have z := advance 167940 (by linarith only [hx]) (by linarith only [hy])
      hX hY hs (sub_nonneg.mpr ha) hv hi.near hi.far
    have hh₀ : tick 70400*h+tick 6500 ≤ Ledger.price Rail.tilt h := le_max_right _ _
    change _ ≤ _ + max (tick 100400*h) (tick 70400*h+tick 22500) at z
    rcases max_choice (tick 100400*h) (tick 70400*h+tick 22500) with hz|hz
    · rw [hz] at z
      unfold rate tick at z
      unfold tick at hh ⊢
      push_cast at z hh ⊢
      linarith only [z,hh,mul_le_mul_of_nonneg_right hh' turnUnit_pos.le]
    · rw [hz] at z
      unfold rate tick at z
      unfold tick at hh₀ ⊢
      push_cast at z hh₀ ⊢
      linarith only [z,hh₀,mul_le_mul_of_nonneg_right hx turnUnit_pos.le]
  let v := q.θ+n-a
  have hv₀ : 0 ≤ v := sub_nonneg.mpr ha
  rw [show a-(q.θ+n) = -v by unfold v; ring,cos_neg,sin_neg,abs_neg] at hv
  have ht₁ : h=X*cos v+Y*sin v+(|cos v|+|sin v|)/2 := by linarith only [hv]
  have hv' := clockwise hd he he' hb hb' (.inl (by linarith only [hx,hy])) ht₁
    ho oo hf hi.enter hi.near hi.far (by unfold v;linarith only [hn,hdir])
  have hc := cos_nonneg_of_mem_Icc (show v ∈ Set.Icc (-(π/2)) (π/2) from
    ⟨by linarith only [hv₀,pi_pos],by linarith only [hv',pi_pos]⟩)
  have hv₁ := sin_nonneg_of_nonneg_of_le_pi hv₀ (by linarith only [hv',pi_pos])
  rw [abs_of_nonneg hc,abs_of_nonneg hv₁] at ht₁
  have z := clockwise_gain hx hy hs hv₀ hv'.le (by linarith only [ht₁]) hi.far
  unfold v at z
  linarith only [z,hh]

theorem tilted {q : Square} {b : Bool}
    (h : Tight (face q b)) (hx : 3/10 ≤ (face q b).a) (hy : 1/2 ≤ (face q b).b) :
    Lead (Ledger.price Rail.tilt) (mirror q) (axis b+tick 80400*((face q b).a+1/2)) := by
  cases b
  · change Tight q at h
    change 3/10 ≤ q.a at hx
    change 1/2 ≤ q.b at hy
    obtain ⟨d,hd,he,he'⟩ := Pressure.polar (y:=q.b)
      (show 0 < q.a by linarith only [hx])
    refine @tilt_lead (mirror q) q.a q.b (beta q.a q.b) d 0 hx hy h.X h.Y h.upper hd he he'
      (arctan_nonneg.mpr (div_nonneg (by linarith only [hy]) (by linarith only [hx])))
      (arctan_lt_pi_div_two _).le ?_ ?_
    · simp only [direction,mirror,beta,neg_div,arctan_neg];ring
    · intro a;rw [roof_eq,add_zero];simp only [mirror];ring
  · change Tight (Three.turn q) at h
    change 3/10 ≤ -q.b at hx
    change 1/2 ≤ q.a at hy
    obtain ⟨d,hd,he,he'⟩ := Pressure.polar (y:=q.b)
      (show 0 < q.a by linarith only [hy])
    have hβ : beta q.a q.b ≤ 0 := by
      rw [beta,←arctan_zero]
      exact arctan_mono (div_nonpos_of_nonpos_of_nonneg (by linarith only [hx]) (by linarith only [hy]))
    refine @tilt_lead (mirror q) (-q.b) q.a (π/2+beta q.a q.b) d (π/2)
      hx hy h.X h.Y h.upper hd ?_ ?_ ?_ ?_ ?_ ?_
    · rw [add_comm,cos_add_pi_div_two,mul_neg,he']
    · rw [add_comm,sin_add_pi_div_two,he]
    · linarith only [show -(π/2) < beta q.a q.b from neg_pi_div_two_lt_arctan _]
    · linarith only [hβ]
    · simp only [direction,mirror,beta,neg_div,arctan_neg];ring
    · intro a
      rw [roof_eq,←sub_sub,cos_sub_pi_div_two,sin_sub_pi_div_two,abs_neg]
      simp only [mirror]
      ring

end
end ElevenPilot.Badge.Pulse
