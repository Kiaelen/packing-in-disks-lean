module
public import Pressure224Data

@[expose] public section

/- Adaptive outer subdivisions bound memory per kernel check.
   Each leaf uses the original verified sweep. -/
namespace ElevenPilot.Pressure.Pressure224
set_option maxRecDepth 8192
set_option maxHeartbeats 900000000
set_option Elab.async false

private theorem part14_12 : table.Cleared 8 14 12 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part14_13 : table.Cleared 8 14 13 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part30_24 : table.Cleared 7 30 24 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part30_25 : table.Cleared 7 30 25 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part31_24 : table.Cleared 7 31 24 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part31_25 : table.Cleared 7 31 25 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part15_12 : table.Cleared 8 15 12 :=
  .split part30_24 part30_25 part31_24 part31_25

private theorem part15_13 : table.Cleared 8 15 13 :=
  Ledger.sweep_sound (by decide +kernel)

theorem quad7_6 : table.Cleared 9 7 6 :=
  .split part14_12 part14_13 part15_12 part15_13

end ElevenPilot.Pressure.Pressure224
