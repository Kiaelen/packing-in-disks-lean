module
public import ClearingLanesA0
public import ClearingLanesA1
public import ClearingLanesB0
public import ClearingLanesB1
public import ClearingLanesB2
public import ClearingLanesB3
public import ClearingLanesB4
public import ClearingLanesC0
public import ClearingLanesC1
public import ClearingLanesD0
public import ClearingLanesD1
public import ClearingLanesD2
public import ClearingLanesD3
public import ClearingLanesD4
public import ClearingLanesD5
public import ClearingLanesE0
public import ClearingLanesE1
public import ClearingLanesE2
public import ClearingLanesE3
public import ClearingLanesE4
public import ClearingLanesE5
public import ClearingLanesF0
public import ClearingLanesF1
public import ClearingLanesF2
public import ClearingLanesF3
public import ClearingLanesF4
public import ClearingLanesF5
@[expose] public section
set_option Elab.async false

/-! From four central intervals to the simultaneous eight-site bounds. -/

namespace ElevenPilot.Clearing.ClearingLanesBridge
noncomputable section
set_option maxHeartbeats 800000000
set_option maxRecDepth 12288

theorem branchB : Shrinks ClearingLanesB0.start ClearingLanes.zone :=
  ClearingLanesB0.sound.trans (
    ClearingLanesB1.sound.trans (
    ClearingLanesB2.sound.trans (
    ClearingLanesB3.sound.trans (
    ClearingLanesB4.sound))))

theorem branchC : Shrinks ClearingLanesC0.start ClearingLanes.zone :=
  ClearingLanesC0.sound.trans (
    ClearingLanesC1.sound)

theorem branchD : Shrinks ClearingLanesD0.start ClearingLanes.zone :=
  ClearingLanesD0.sound.trans (
    ClearingLanesD1.sound.trans (
    ClearingLanesD2.sound.trans (
    ClearingLanesD3.sound.trans (
    ClearingLanesD4.sound.trans (
    ClearingLanesD5.sound)))))

theorem branchE : Shrinks ClearingLanesE0.start ClearingLanes.zone :=
  ClearingLanesE0.sound.trans (
    ClearingLanesE1.sound.trans (
    ClearingLanesE2.sound.trans (
    ClearingLanesE3.sound.trans (
    ClearingLanesE4.sound.trans (
    ClearingLanesE5.sound)))))

theorem branchF : Shrinks ClearingLanesF0.start ClearingLanes.zone :=
  ClearingLanesF0.sound.trans (
    ClearingLanesF1.sound.trans (
    ClearingLanesF2.sound.trans (
    ClearingLanesF3.sound.trans (
    ClearingLanesF4.sound.trans (
    ClearingLanesF5.sound)))))

theorem sound : Shrinks ClearingLanes.central ClearingLanes.zone := by
  refine ClearingLanesA0.sound.trans (ClearingLanesA1.sound.trans ?_)
  refine Shrinks.cut 5 1 (-140000) ?_ ?_
  · exact (Shrinks.basic (by decide +kernel)).trans branchB
  refine Shrinks.cut 5 1 140000 ?_ ?_
  rotate_left
  · exact (Shrinks.basic (by decide +kernel)).trans branchC
  refine Shrinks.cut 1 1 (-200000) ?_ ?_
  rotate_left
  · exact (Shrinks.basic (by decide +kernel)).trans branchD
  refine Shrinks.cut 6 1 240000 ?_ ?_
  · exact (Shrinks.basic (by decide +kernel)).trans branchE
  refine Shrinks.cut 2 1 780000 ?_ ?_
  · exact Shrinks.basic (by decide +kernel)
  exact (Shrinks.basic (by decide +kernel)).trans branchF

end
end ElevenPilot.Clearing.ClearingLanesBridge
