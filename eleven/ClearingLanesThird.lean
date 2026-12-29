module
public import ClearingLanes
public import ClearingArmH0
public import ClearingArmG1
public import ClearingArmG4
public import ClearingArmG7
@[expose] public section

namespace ElevenPilot.Clearing.ClearingLanesThird
noncomputable section
set_option maxHeartbeats 800000000
set_option maxRecDepth 12288

open Strips
def book : Code := [
  ⟨b3_domain,b3⟩,
  ⟨a4_domain,a4⟩,
  ⟨r2_domain,r2⟩,
  ⟨r1_domain,r1⟩,
  ⟨l4_domain,l4⟩,
  ⟨l1_domain,l1⟩,
  ⟨a5_domain,a5⟩,
  ⟨r0_domain,r0⟩,
  ⟨l0_domain,l0⟩,
  ⟨m0_domain,m0⟩,
  ⟨r3_domain,r3⟩,
  ⟨h0_domain,h0⟩,
  ⟨g1_domain,g1⟩,
  ⟨g4_domain,g4⟩,
  ⟨g7_domain,g7⟩]
theorem admitted : Licensed book := by
  unfold book
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => b3_holds h.toInput p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => a4_holds h.toInput p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => r2_holds h.toInput p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => r1_holds h.toInput p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => l4_holds h.toInput p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => l1_holds h.toInput p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => a5_holds h.toInput p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => r0_holds h.toInput p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => l0_holds h.toInput p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => m0_holds h.toInput p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => r3_holds h.toInput p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => h0_holds h.toInput p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => g1_holds h.toInput p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => g4_holds h.toInput p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => g7_holds h.toInput p
  exact Licensed.base

end
end ElevenPilot.Clearing.ClearingLanesThird
