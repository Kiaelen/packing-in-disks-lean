module
public import ClearingInner0
public import ClearingInner1
public import ClearingInner2
public import ClearingInner3
public import ClearingInner4
public import ClearingInner5
public import ClearingInner6
public import ClearingInner7
public import ClearingInner8
public import ClearingInner9
public import ClearingInner10
public import ClearingInner11
@[expose] public section

namespace ElevenPilot.Clearing.ClearingAnnulus
noncomputable section
set_option maxHeartbeats 800000000
set_option maxRecDepth 12288

def result := ClearingInner11.result
theorem sound : Shrinks ClearingInner0.start result := (((((((((((ClearingInner0.sound.trans ClearingInner1.sound).trans ClearingInner2.sound).trans ClearingInner3.sound).trans ClearingInner4.sound).trans ClearingInner5.sound).trans ClearingInner6.sound).trans ClearingInner7.sound).trans ClearingInner8.sound).trans ClearingInner9.sound).trans ClearingInner10.sound).trans ClearingInner11.sound)

end
end ElevenPilot.Clearing.ClearingAnnulus
