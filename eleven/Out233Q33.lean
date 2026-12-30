module
public import Out233Data

@[expose] public section

/- Adaptive outer subdivisions bound memory per kernel check.
   Each leaf uses the original verified sweep. -/
namespace ElevenPilot.Pressure.Out233
set_option maxRecDepth 8192
set_option maxHeartbeats 900000000
set_option Elab.async false

private theorem part6_6 : table.Cleared 8 6 6 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part6_7 : table.Cleared 8 6 7 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part7_6 : table.Cleared 8 7 6 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part7_7 : table.Cleared 8 7 7 :=
  Ledger.sweep_sound (by decide +kernel)

theorem quad3_3 : table.Cleared 9 3 3 :=
  .split part6_6 part6_7 part7_6 part7_7

end ElevenPilot.Pressure.Out233
