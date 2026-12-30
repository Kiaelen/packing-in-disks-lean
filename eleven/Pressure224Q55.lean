module
public import Pressure224Data

@[expose] public section

/- Adaptive outer subdivisions bound memory per kernel check.
   Each leaf uses the original verified sweep. -/
namespace ElevenPilot.Pressure.Pressure224
set_option maxRecDepth 8192
set_option maxHeartbeats 900000000
set_option Elab.async false

private theorem part10_10 : table.Cleared 8 10 10 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part20_22 : table.Cleared 7 20 22 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part20_23 : table.Cleared 7 20 23 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part21_22 : table.Cleared 7 21 22 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part42_46 : table.Cleared 6 42 46 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part42_47 : table.Cleared 6 42 47 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part43_46 : table.Cleared 6 43 46 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part43_47 : table.Cleared 6 43 47 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part21_23 : table.Cleared 7 21 23 :=
  .split part42_46 part42_47 part43_46 part43_47

private theorem part10_11 : table.Cleared 8 10 11 :=
  .split part20_22 part20_23 part21_22 part21_23

private theorem part11_10 : table.Cleared 8 11 10 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part11_11 : table.Cleared 8 11 11 :=
  Ledger.sweep_sound (by decide +kernel)

theorem quad5_5 : table.Cleared 9 5 5 :=
  .split part10_10 part10_11 part11_10 part11_11

end ElevenPilot.Pressure.Pressure224
