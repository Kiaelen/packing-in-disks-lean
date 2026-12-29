module
public import ClearingBands
public import ClearingWarmA
public import ClearingWarmB
public import ClearingWarmC
public import ClearingCoolA
public import ClearingCoolB
public import ClearingCoolC
public import ClearingLanesBridge
public import ClearingTop
public import ClearingCold
@[expose] public section

/-! ## The (2,3,3) branch

We distinguish four intervals of the transverse coordinate of T. In the
two middle intervals the transverse coordinate at outer site 5 determines
whether a further split is used. Both children include their common
boundary. The final implications, including the return to an absolute
geometric chart, hold for both orientations.
-/
namespace ElevenPilot.Clearing
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

theorem central_bound : Shrinks guarded ClearingLanes.central := by
  refine Shrinks.cut 0 1 (-560000) ClearingTop.sound ?_
  refine Shrinks.cut 0 1 (-470000) ?_ ?_
  · refine Shrinks.cut 4 1 (-1060000) ?_ ?_
    · refine Shrinks.cut 0 1 (-520000) ?_ ?_
      · exact (Shrinks.basic (by decide +kernel)).trans ClearingWarmA.sound
      · exact (Shrinks.basic (by decide +kernel)).trans ClearingWarmB.sound
    exact (Shrinks.basic (by decide +kernel)).trans ClearingWarmC.sound
  refine Shrinks.cut 0 1 (-410000) ?_ ?_
  · refine Shrinks.cut 4 1 (-1060000) ?_ ?_
    · refine Shrinks.cut 0 1 (-440000) ?_ ?_
      · exact (Shrinks.basic (by decide +kernel)).trans ClearingCoolA.sound
      · exact (Shrinks.basic (by decide +kernel)).trans ClearingCoolB.sound
    exact (Shrinks.basic (by decide +kernel)).trans ClearingCoolC.sound
  exact (Shrinks.basic (by decide +kernel)).trans Cold.Witness.finish

theorem all233 : Reduce233 :=
  reduce_bands central_bound ClearingLanesBridge.sound

end
end ElevenPilot.Clearing
