module
public import Soft233Data

@[expose] public section

/- Adaptive outer subdivisions bound memory per kernel check.
   Each leaf uses the original verified sweep. -/
namespace ElevenPilot.Pressure.Soft233
set_option maxRecDepth 8192
set_option maxHeartbeats 900000000
set_option Elab.async false

private theorem part8_12 : table.Cleared 7 8 12 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part8_13 : table.Cleared 7 8 13 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part9_12 : table.Cleared 7 9 12 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part18_26 : table.Cleared 6 18 26 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part18_27 : table.Cleared 6 18 27 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part19_26 : table.Cleared 6 19 26 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part19_27 : table.Cleared 6 19 27 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part9_13 : table.Cleared 7 9 13 :=
  .split part18_26 part18_27 part19_26 part19_27

theorem quad4_6 : table.Cleared 8 4 6 :=
  .split part8_12 part8_13 part9_12 part9_13

end ElevenPilot.Pressure.Soft233
