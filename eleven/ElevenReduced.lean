module
public import Eleven1114
public import ElevenFrontier

@[expose] public section

/-! ## Four remaining patterns at the rational radius 2.214 -/

namespace ElevenPilot
open Twelve
noncomputable section

theorem reduced {Q : Fin 11 → Square} {s : ℝ} (p : Packing Q s) (hs : s ≤ (1107/500)^2) :
    (countIn Q = 3 ∧ ∃ q t u O,
      (ThreeCore q t u O s 2 2 4 ∨ ThreeCore q t u O s 2 3 3) ∧
      xmax q < 21/25 ∧ xmax t < 21/25 ∧ xmax u < 21/25) ∨
    (countIn Q = 4 ∧ ∃ q t u v,
      FourCycleAll q t u v 1 1 2 3 ∨ FourCycleAll q t u v 1 2 2 2) := by
  rcases frontier p hs with h|⟨hc,_⟩
  · exact .inl h
  · exact .inr ⟨hc,last_two p hs hc⟩

end
end ElevenPilot
