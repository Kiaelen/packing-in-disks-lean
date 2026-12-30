module
public import Soft233Data

@[expose] public section

/- Adaptive outer subdivisions bound memory per kernel check.
   Each leaf uses the original verified sweep. -/
namespace ElevenPilot.Pressure.Soft233
set_option maxRecDepth 8192
set_option maxHeartbeats 900000000
set_option Elab.async false

private theorem part12_8 : table.Cleared 7 12 8 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part12_9 : table.Cleared 7 12 9 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part13_8 : table.Cleared 7 13 8 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part13_9 : table.Cleared 7 13 9 :=
  Ledger.sweep_sound (by decide +kernel)

theorem quad6_4 : table.Cleared 8 6 4 :=
  .split part12_8 part12_9 part13_8 part13_9

end ElevenPilot.Pressure.Soft233
