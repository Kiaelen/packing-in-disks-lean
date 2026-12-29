module
public import BadgeReduction
public import PulseShadeChecked
public import PulseStripChecked
public import PulseOtherChecked
@[expose] public section

/-! ## Applying the complete pivot cover to either reflected chart -/
namespace ElevenPilot
open Twelve StarterPanel Badge Badge.Pulse

theorem no224_of_ready {q t u : Square} {O : Fin 8 → Square} {s : ℝ}
    (h : ThreeCore q t u O s 2 2 4) (hs : s ≤ R^2)
    (ready : PulseAtlas.rail.Ready 26 PulseAtlas.code PulseAtlas.cue) : False := by
  have hv : PulseStrip.deck.Valid := ⟨⟨PulseAtlas.cue,ready⟩,PulseShade.checked⟩
  have hc : Clear PulseStrip.deck whole := PulseOther.outside PulseStrip.strip
  rcases Badge.reduction h hs with ⟨b,c,⟨p⟩⟩|⟨b,c,⟨p⟩⟩
  · exact Clear.exhausted hc hv p
  · exact Clear.exhausted hc hv p

end ElevenPilot
