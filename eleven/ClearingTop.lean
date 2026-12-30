module
public import ClearingTopLow0
public import ClearingTopLow1
public import ClearingTopLow2
public import ClearingTopLow3
public import ClearingTopLow4
public import ClearingTopLow5
public import ClearingTopLow6
public import ClearingTopWide0
public import ClearingTopHigh0
public import ClearingTopHigh1
public import ClearingTopHigh2
public import ClearingTopHigh3
public import ClearingTopHigh4
public import ClearingTopHigh5
public import ClearingTopHigh6
public import ClearingTopHigh7
public import ClearingTopHigh8
public import ClearingTopHigh9
public import ClearingTopHigh10
public import ClearingTopHigh11
public import ClearingTopHigh12
@[expose] public section
set_option Elab.async false

/-! Exclusion when the reflected inner ordinate is at least 0.56. -/

namespace ElevenPilot.Clearing.ClearingTop
noncomputable section
set_option maxHeartbeats 800000000
set_option maxRecDepth 12288

theorem low_empty {C : Domain} : Shrinks ClearingTopLow0.start C :=
  ClearingTopLow0.sound.trans (
    ClearingTopLow1.sound.trans (
    ClearingTopLow2.sound.trans (
    ClearingTopLow3.sound.trans (
    ClearingTopLow4.sound.trans (
    ClearingTopLow5.sound.trans (
    ClearingTopLow6.sound))))))

theorem high_empty {C : Domain} : Shrinks ClearingTopHigh0.start C :=
  ClearingTopHigh0.sound.trans (
    ClearingTopHigh1.sound.trans (
    ClearingTopHigh2.sound.trans (
    ClearingTopHigh3.sound.trans (
    ClearingTopHigh4.sound.trans (
    ClearingTopHigh5.sound.trans (
    ClearingTopHigh6.sound.trans (
    ClearingTopHigh7.sound.trans (
    ClearingTopHigh8.sound.trans (
    ClearingTopHigh9.sound.trans (
    ClearingTopHigh10.sound.trans (
    ClearingTopHigh11.sound.trans (
    ClearingTopHigh12.sound))))))))))))

theorem impossible {C : Domain} : Shrinks (leftHalf guarded 0 1 (-560000)) C := by
  refine Shrinks.cut 4 1 (-1060000) ?_ ?_
  · exact (Shrinks.basic (by decide +kernel)).trans low_empty
  exact (Shrinks.basic (by decide +kernel)).trans (ClearingTopWide0.sound.trans high_empty)

theorem sound : Shrinks (leftHalf guarded 0 1 (-560000)) ClearingLanes.central := impossible

end
end ElevenPilot.Clearing.ClearingTop
