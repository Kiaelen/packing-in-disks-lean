module
public import ClearingBond
public import ClearingDropLaw
@[expose] public section

/-! ## The additional price on the lower band -/
namespace ElevenPilot.Clearing
noncomputable section

def lowerCode : Code := [⟨dropBox,dropRow⟩]

theorem lowerLicensed : Licensed lowerCode := by
  refine Licensed.cons ?_ Licensed.base
  intro F h p
  obtain ⟨q, hq⟩ := h.carrier
  exact from_dropBox hq h.toInput p

end
end ElevenPilot.Clearing
