module
public import ClearingLowerBand0
public import ClearingLowerBand1
public import ClearingLowerBand2
public import ClearingLowerBand3
public import ClearingLowerBand4
public import ClearingLowerBand5
public import ClearingLowerBand6
public import ClearingLowerBand7
public import ClearingLowerBand8
public import ClearingLowerBand9
@[expose] public section

namespace ElevenPilot.Clearing.ClearingLowerBand
noncomputable section
set_option maxHeartbeats 800000000
set_option maxRecDepth 12288

theorem sound {C : Domain} : Shrinks ClearingLowerBand0.start C := (((((((((ClearingLowerBand0.sound.trans ClearingLowerBand1.sound).trans ClearingLowerBand2.sound).trans ClearingLowerBand3.sound).trans ClearingLowerBand4.sound).trans ClearingLowerBand5.sound).trans ClearingLowerBand6.sound).trans ClearingLowerBand7.sound).trans ClearingLowerBand8.sound).trans ClearingLowerBand9.sound)

end
end ElevenPilot.Clearing.ClearingLowerBand
