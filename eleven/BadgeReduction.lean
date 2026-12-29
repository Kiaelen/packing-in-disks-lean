module
public import BadgeClassified
public import BadgeAxis
@[expose] public section

namespace ElevenPilot.Badge
open Real Twelve StarterPanel
noncomputable section

theorem reduction {q t u : Square} {O : Fin 8 → Square} {s : ℝ}
    (h : ThreeCore q t u O s 2 2 4) (hs : s ≤ R^2) :
    (∃ b c, Nonempty (Ridge q t u b c)) ∨
    (∃ b c, Nonempty (Ridge (mirror u) (mirror t) (mirror q) b c)) := by
  rcases classified h hs with ⟨b,c,p⟩|⟨b,c,p⟩
  · exact .inl ⟨b,c,⟨ridge h hs p⟩⟩
  · exact .inr ⟨b,c,⟨reflected h hs p⟩⟩

end
end ElevenPilot.Badge
