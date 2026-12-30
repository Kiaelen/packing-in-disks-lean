module
public import Soft233Data

@[expose] public section

/- Adaptive outer subdivisions bound memory per kernel check.
   Each leaf uses the original verified sweep. -/
namespace ElevenPilot.Pressure.Soft233
set_option maxRecDepth 8192
set_option maxHeartbeats 900000000
set_option Elab.async false

private theorem part8_14 : table.Cleared 7 8 14 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part8_15 : table.Cleared 7 8 15 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part18_28 : table.Cleared 6 18 28 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part18_29 : table.Cleared 6 18 29 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part19_28 : table.Cleared 6 19 28 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part19_29 : table.Cleared 6 19 29 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part9_14 : table.Cleared 7 9 14 :=
  .split part18_28 part18_29 part19_28 part19_29

private theorem part9_15 : table.Cleared 7 9 15 :=
  Ledger.sweep_sound (by decide +kernel)

theorem quad4_7 : table.Cleared 8 4 7 :=
  .split part8_14 part8_15 part9_14 part9_15

end ElevenPilot.Pressure.Soft233
