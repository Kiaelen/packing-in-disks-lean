module
public import ClearingLanes
public import ClearingStripe
public import ClearingTopArmTOPX0R2
public import ClearingTopArmTOPP0R0
public import ClearingTopArmHIGH0LEFT
public import ClearingTopArmHIGH2RIGHT
public import ClearingTopArmHIGH7RIGHT
@[expose] public section

namespace ElevenPilot.Clearing.ClearingTopHighBook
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
  ⟨foundation,lowerBandRow⟩,
  ⟨foundation,upperBandRow⟩,
  ⟨topx0r2_domain,topx0r2⟩,
  ⟨topp0r0_domain,topp0r0⟩,
  ⟨high0left_domain,high0left⟩,
  ⟨high2right_domain,high2right⟩,
  ⟨high7right_domain,high7right⟩]
theorem valid : Licensed book := by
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
  · exact fun {_} h p => lowerBand_holds h
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => upperBand_holds h
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => topx0r2_holds h p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => topp0r0_holds h p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => high0left_holds h.toInput p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => high2right_holds h p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => high7right_holds h p
  exact Licensed.base

end
end ElevenPilot.Clearing.ClearingTopHighBook
