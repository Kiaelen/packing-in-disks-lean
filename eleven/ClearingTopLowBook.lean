module
public import ClearingLanes
public import ClearingStripe
public import ClearingTopArmTOPLOW
public import ClearingTopArmTOPX0R2
@[expose] public section

namespace ElevenPilot.Clearing.ClearingTopLowBook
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
  ⟨toplow_domain,toplow⟩,
  ⟨topx0r2_domain,topx0r2⟩]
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
  · exact fun {_} h p => toplow_holds h p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => topx0r2_holds h p
  exact Licensed.base

end
end ElevenPilot.Clearing.ClearingTopLowBook
