module
public import RimNearSAT
@[expose] public section

/-! ## A two-sided price improvement for the nearly aligned endpoints -/
namespace ElevenPilot.Clearing
open Real Twelve Pressure Pressure.Rim StarterPanel
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

structure Carrier (q : Square) (F : Fin 8 → Square) : Prop where
  ends : Boost.Ends q (mirror (F 0)) (π+(F 0).θ-q.θ)
  qt : ∀ p, q.inside p → ¬(F 0).inside p
  qu : ∀ p, q.inside p → ¬(F 7).inside p
  gq : ∀ p, (F 6).inside p → ¬q.inside p

variable {q : Square} {F : Fin 8 → Square}

def Low (F : Fin 8 → Square) (k : ℝ) : Prop :=
  k*(2-(F 0).a-(F 6).a) ≤ π+(F 0).θ-(F 6).θ

theorem Carrier.nearEnd (p : Outside F) (v : Carrier q F) :
    Rim.NearEnd (F 6) q (origin F) := by
  refine ⟨p.seven,p.wall 6,v.ends.start.toRegular,v.ends.short.2.2.1,?_⟩
  have hh := v.ends.free
  have he := v.ends.used
  simp only [mirror] at hh he
  unfold origin
  constructor <;> linarith only [hh,he]

theorem Carrier.cheap (v : Carrier q F) (p : Outside F) (h : Close F) :
    Low F (133/100) := by
  let e := π+(F 0).θ-q.θ
  let d := q.θ-(F 6).θ
  have eq : e+d=π+(F 0).θ-(F 6).θ := by unfold e d; ring
  have hp : -5/100 ≤ e+d := h.p.trans eq.ge
  have hP : e+d ≤ 2/100 := eq.le.trans h.P
  have n := v.nearEnd p
  have cap : 4*(1+q.a-(F 6).a) ≤ d := n.strong v.gq
  have used : 0 ≤ e+rate*(q.a+(F 0).a-1) := v.ends.free
  have due : 0 ≤ e+11/2*(q.a+(F 0).a-1) := v.ends.due
  have free : 99/100 ≤ q.a+(F 0).a := v.ends.short.1
  have hu : e ≤ 7/100 := v.ends.short.2.1
  unfold Low
  rw [←eq]
  rcases le_total e (-8/100) with large|small
  · have r : 0 ≤ q.a+(F 0).a-1 := by linarith only [due,large]
    linarith only [hp,cap,large,used,mul_le_mul_of_nonneg_right rate_bounds.2 r]
  have x : 49/100 ≤ q.a := by linarith only [free,h.tX]
  have X : q.a ≤ 575/1000 := by linarith only [cap,h.gX,hP,small]
  obtain ⟨ha,hb⟩ := Nearby.angle (q:=q) h rfl hu
  have ht := Nearby.transverse ha (by linarith only [hb,small]) x X
    (by linarith only [v.ends.start.y]) p.u h.uy h.uY v.qu (by ring)
  have base : 133/100*(1-q.a-(F 0).a) ≤ e := by
    rcases le_total e 0 with z|z
    · have a := Nearby.anchors v.qt v.ends.start p.t x ht.1 h.tx h.ty rfl small z
      linarith only [a,z]
    · linarith only [due,z]
  rcases le_total 0 d with z|z
  · linarith only [base,cap,z]
  have y := ht.2 (by linarith only [hb,hp,z]) (by linarith only [cap,h.gX,z])
  have k := Nearby.radial n v.gq (by linarith only [cap,h.gX,z]) y h.gy
    (show d=q.θ-(F 6).θ by rfl) (by linarith only [hp,hu]) z
  rcases le_total (-55/1000) d with b|b
  · linarith only [base,k.2 b,z]
  · linarith only [due,k.1,hp,b]

theorem Carrier.low (v : Carrier q F) (p : Outside F) (h : Close F)
    {k : ℝ} (hk : 133/100 ≤ k) (hK : k ≤ 4) : Low F k := by
  have m := v.cheap p h
  unfold Low at m ⊢
  rcases le_total 0 (2-(F 0).a-(F 6).a) with z|z
  · exact (mul_le_mul_of_nonneg_right hK z).trans p.prices.2
  · exact (mul_le_mul_of_nonpos_right hk z).trans m

end
end ElevenPilot.Clearing
