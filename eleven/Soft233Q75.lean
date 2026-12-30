module
public import Soft233Data

@[expose] public section

/- Adaptive outer subdivisions bound memory per kernel check.
   Each leaf uses the original verified sweep. -/
namespace ElevenPilot.Pressure.Soft233
set_option maxRecDepth 8192
set_option maxHeartbeats 900000000
set_option Elab.async false

private theorem part14_10 : table.Cleared 7 14 10 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part14_11 : table.Cleared 7 14 11 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part15_10 : table.Cleared 7 15 10 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part30_22 : table.Cleared 6 30 22 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part30_23 : table.Cleared 6 30 23 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part31_22 : table.Cleared 6 31 22 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part31_23 : table.Cleared 6 31 23 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part15_11 : table.Cleared 7 15 11 :=
  .split part30_22 part30_23 part31_22 part31_23

theorem quad7_5 : table.Cleared 8 7 5 :=
  .split part14_10 part14_11 part15_10 part15_11

end ElevenPilot.Pressure.Soft233
