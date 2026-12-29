module
public import ClearingColdTable
public import ClearingColdBlock
public import ClearingLanes
public import ClearingColdArm0
public import ClearingColdArm1
public import ClearingColdArm2
public import ClearingColdArm3
public import ClearingColdArm4
public import ClearingColdArm5
@[expose] public section

namespace ElevenPilot.Clearing.Cold.Tariff
noncomputable section
set_option maxHeartbeats 1500000000
set_option maxRecDepth 32768

open Strips
theorem certified : Licensed book := by
  unfold book
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => zzq3r1_holds h p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => wcx3r1_holds h p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => wcrz2_holds h p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => cd1630_holds h.toInput p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => wcp3r1_holds h p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => cd0641_holds h p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => cz021_holds h p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => cz110_holds h.toInput p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => wcrz3_holds h p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => cz120_holds h.toInput p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => czl_holds h.toInput p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => zzq3r3_holds h p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => wcx3r5_holds h p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => wcl11_holds h.toInput p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => wcx3l7_holds h.toInput p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => l0_holds h.toInput p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => wcr11_holds h p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => cd0631_holds h p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => zzq3l2_holds h.toInput p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => wcx3l2_holds h.toInput p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => cd0610_holds h p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => zzq3l5_holds h.toInput p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => m0_holds h.toInput p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => wcx3r7_holds h p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => l4_holds h.toInput p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => cd0430_holds h p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => cd1400_holds h.toInput p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => cd1430_holds h.toInput p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => r0_holds h.toInput p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => r2_holds h.toInput p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => cd0421_holds h p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h p => r3_holds h.toInput p
  refine Licensed.cons ?_ ?_
  · exact fun {_} h _ => lowerBand_holds h
  refine Licensed.cons ?_ ?_
  · exact fun {_} h _ => upperBand_holds h
  exact Licensed.base

end
end ElevenPilot.Clearing.Cold.Tariff
