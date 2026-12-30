module
public import Soft233Data

@[expose] public section

/- Adaptive outer subdivisions bound memory per kernel check.
   Each leaf uses the original verified sweep. -/
namespace ElevenPilot.Pressure.Soft233
set_option maxRecDepth 8192
set_option maxHeartbeats 900000000
set_option Elab.async false

private theorem part40_56 : table.Cleared 5 40 56 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part40_57 : table.Cleared 5 40 57 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part41_56 : table.Cleared 5 41 56 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part41_57 : table.Cleared 5 41 57 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part20_28 : table.Cleared 6 20 28 :=
  .split part40_56 part40_57 part41_56 part41_57

private theorem part20_29 : table.Cleared 6 20 29 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part21_28 : table.Cleared 6 21 28 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part21_29 : table.Cleared 6 21 29 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part10_14 : table.Cleared 7 10 14 :=
  .split part20_28 part20_29 part21_28 part21_29

private theorem part10_15 : table.Cleared 7 10 15 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part22_28 : table.Cleared 6 22 28 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part22_29 : table.Cleared 6 22 29 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part23_28 : table.Cleared 6 23 28 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part46_58 : table.Cleared 5 46 58 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part92_118 : table.Cleared 4 92 118 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part92_119 : table.Cleared 4 92 119 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part93_118 : table.Cleared 4 93 118 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part93_119 : table.Cleared 4 93 119 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part46_59 : table.Cleared 5 46 59 :=
  .split part92_118 part92_119 part93_118 part93_119

private theorem part47_58 : table.Cleared 5 47 58 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part47_59 : table.Cleared 5 47 59 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part23_29 : table.Cleared 6 23 29 :=
  .split part46_58 part46_59 part47_58 part47_59

private theorem part11_14 : table.Cleared 7 11 14 :=
  .split part22_28 part22_29 part23_28 part23_29

private theorem part11_15 : table.Cleared 7 11 15 :=
  Ledger.sweep_sound (by decide +kernel)

theorem quad5_7 : table.Cleared 8 5 7 :=
  .split part10_14 part10_15 part11_14 part11_15

end ElevenPilot.Pressure.Soft233
