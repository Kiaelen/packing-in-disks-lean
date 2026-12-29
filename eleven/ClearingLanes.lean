module
public import ClearingBond
public import ClearingStrips
public import ClearingArmR3
@[expose] public section

namespace ElevenPilot.Clearing.ClearingLanes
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
  ⟨r3_domain,r3⟩]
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
  exact Licensed.base
def central : Domain := ![⟨430000,-560000,-1989676,560000,-470000,-1413716⟩,
    ⟨1400000,-630000,-2024582,1657000,30000,-1553343⟩,
    ⟨620000,350000,-2373648,1657000,1410000,-1535889⟩,
    ⟨880000,-125000,-820305,1657000,125000,-139626⟩,
    ⟨640000,-1120000,767944,1340000,-850000,1308997⟩,
    ⟨880000,-700000,767944,1657000,280000,1553344⟩,
    ⟨1300000,120000,1099557,1630000,770000,1658063⟩,
    ⟨580000,-30000,-1466077,657010,110000,1099558⟩]
def zone : Domain := ![⟨430000,-560000,-1989676,560000,-470000,-1413716⟩,
    ⟨1400000,-630000,-2024582,1657000,-200000,-1553343⟩,
    ⟨620000,350000,-2373648,1657000,780000,-1535889⟩,
    ⟨880000,-125000,-820305,1657000,125000,-139626⟩,
    ⟨640000,-1120000,767944,1340000,-850000,1308997⟩,
    ⟨880000,-140000,767944,1657000,140000,1553344⟩,
    ⟨1300000,240000,1099557,1630000,625000,1658063⟩,
    ⟨580000,-30000,-1466077,657010,110000,1099558⟩]

end
end ElevenPilot.Clearing.ClearingLanes
