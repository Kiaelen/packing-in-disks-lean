module
public import RimStage
public import Soft233Scheme
public import Out233Cuts
@[expose] public section

namespace ElevenPilot.Pressure.Rim
set_option maxHeartbeats 800000000
set_option maxRecDepth 8192

theorem checked : valid Soft233.table Out233.table = true := by decide +kernel

end ElevenPilot.Pressure.Rim
