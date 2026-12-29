module
public import ElevenReduced
public import P1123Done
public import P1222Done

@[expose] public section

/-! ## Exactly three inner squares, with all eight outer witnesses -/
namespace ElevenPilot
open Twelve
noncomputable section

theorem exactly_three {Q : Fin 11 → Square} {s : ℝ} (p : Packing Q s)
    (hs : s ≤ (1107/500)^2) :
    countIn Q = 3 ∧ ∃ q t u O,
      (ThreeCore q t u O s 2 2 4 ∨ ThreeCore q t u O s 2 3 3) ∧
      xmax q < 21/25 ∧ xmax t < 21/25 ∧ xmax u < 21/25 := by
  rcases reduced p hs with h|⟨_,q,t,u,v,h|h⟩
  · exact h
  · exact (Path.C1123.impossible h).elim
  · exact (Path.C1222.impossible h).elim

end
end ElevenPilot
