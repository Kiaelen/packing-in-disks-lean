module
public import Pressure224Scheme
public import PressureGap
@[expose] public section

/-! ## Exclusion of the two nominal gap pairs in a 2+2+4 packing

The numerical step is a proof of four inequalities for every feasible
turn at any signed height. The nominal-axis inequalities, including the
change of optimal separating face, are exact statements over ℝ.
-/
namespace ElevenPilot.Pressure
open Real Twelve StarterPanel
noncomputable section
set_option maxHeartbeats 1200000

variable {q t u : Square} {O : Fin 8 → Square} {s : ℝ}

theorem balance224 (h : ThreeCore q t u O s 2 2 4) (hs : s ≤ R^2)
    {x y : ℝ} (a : Charged 167940 q t x) (b : Charged 167940 t u y) :
    x+y ≤ 2*π+4*rate-200*turnUnit := by
  obtain ⟨x₁,x₂,ha,hb,hx⟩ := a
  obtain ⟨y₁,y₂,hc,hd,hy⟩ := b
  have ht := Pressure224.certified.balance h hs hb hd ha hc
  unfold rate tick
  unfold tick at ht
  push_cast at ht ⊢
  have hp : 184320*turnUnit = π := by unfold turnUnit; ring
  linarith only [hp,ht,hx,hy]

theorem no_charged224 (h : ThreeCore q t u O s 2 2 4) (hs : s ≤ R^2)
    (a : Charged 167940 q t (π+2*rate)) (b : Charged 167940 t u (π+2*rate)) : False := by
  linarith only [balance224 h hs a b,turnUnit_pos]

def Priced (q t : Square) : Prop :=
  ∃ b c, Tight (face q b) ∧ Tight (face (mirror t) c) ∧
    |t.θ-q.θ+axis b+axis c-π| ≤ π/4

theorem Priced.charge (p : ℤ) (h : Priced q t)
    (hd : ∀ z, q.inside z → ¬t.inside z) : Charged p q t (π+2*rate) := by
  obtain ⟨b,c,hq,ht,ha⟩ := h
  exact charged p hd hq ht ha

theorem no_priced224 (h : ThreeCore q t u O s 2 2 4) (hs : s ≤ R^2)
    (a : Priced q t) (b : Priced t u) : False :=
  no_charged224 h hs (a.charge _ h.cycle.1.separated) (b.charge _ h.cycle.2.1.separated)

end
end ElevenPilot.Pressure
