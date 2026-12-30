module
public import ClearingColdBook
public import ClearingColdProof13
public import ClearingColdProof21
@[expose] public section
set_option Elab.async false

namespace ElevenPilot.Clearing.Cold.Witness
noncomputable section
set_option maxHeartbeats 1500000000
set_option maxRecDepth 32768

theorem low {C : Domain} : Shrinks (rightHalf guarded 0 1 (-410000)) C := by
  refine Shrinks.cut 4 1 (-1060000) ?_ ?_
  · exact (Shrinks.basic (B:=start63) (by decide +kernel)).trans (sound63 Tariff.certified)
  · exact (Shrinks.basic (B:=start95) (by decide +kernel)).trans (sound95 Tariff.certified)

theorem finish : Shrinks (rightHalf guarded 0 1 (-410000)) ClearingLanes.central := low

end
end ElevenPilot.Clearing.Cold.Witness
