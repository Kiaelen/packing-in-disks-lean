module
public import ClearingZoom0
public import ClearingZoom1
public import ClearingZoom2
public import ClearingZoom3
public import ClearingZoom4
public import ClearingZoom5
public import ClearingZoom6
public import ClearingZoom7
@[expose] public section

namespace ElevenPilot.Clearing.ClearingZoom
noncomputable section
set_option maxHeartbeats 800000000
set_option maxRecDepth 12288

def result := ClearingZoom7.result
theorem sound : Reduces ClearingZoom0.start result := ((((((((ClearingZoom0.sound).trans ClearingZoom1.sound).trans ClearingZoom2.sound).trans ClearingZoom3.sound).trans ClearingZoom4.sound).trans ClearingZoom5.sound).trans ClearingZoom6.sound).trans ClearingZoom7.sound)

end
end ElevenPilot.Clearing.ClearingZoom
