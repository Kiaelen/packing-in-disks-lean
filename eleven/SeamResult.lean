module
public import SeamBind
public import TurnRegular
@[expose] public section

/-! # Unconditional marked-square restriction for the 2+3+3 pattern -/
namespace ElevenPilot.Pressure.Seam
open Real Twelve StarterPanel
noncomputable section

variable {q t u : Square} {O : Fin 8 → Square} {s : ℝ}

theorem restriction (h : ThreeCore q t u O s 2 3 3) (hs : s ≤ R^2) :
    ∃ b c, GapInfo q t b c ∧
      (Beside u (O 5) (time t c) ∨
       Beside (mirror u) (mirror (O 4)) (-q.θ-2*π+fee q b)) := by
  obtain ⟨b,c,hq,ht,he⟩ := Short.regular h hs
  exact ⟨b,c,bind h hs hq ht he⟩

end
end ElevenPilot.Pressure.Seam
