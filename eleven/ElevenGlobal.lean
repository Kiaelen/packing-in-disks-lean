module
public import Eleven233
public import Eleven224
public import ElevenStages
public import ElevenThreshold
@[expose] public section

/-! ## From the two exclusions to the exact threshold -/
namespace ElevenPilot
open Real Twelve SquareGrid Quadratic ElevenRoot
noncomputable section

theorem all224 : Reject224 := by
  intro q t u O s h hs
  exact no224 h (hs.trans (by norm_num [SearchCap,StarterPanel.R]))

theorem global_result : ElevenRoot.Complete := by
  intro x he hc
  exact reduced_assembly all224 Clearing.all233 he hc

end
end ElevenPilot
