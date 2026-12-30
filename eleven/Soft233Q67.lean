module
public import Soft233Data

@[expose] public section

/- Adaptive outer subdivisions bound memory per kernel check.
   Each leaf uses the original verified sweep. -/
namespace ElevenPilot.Pressure.Soft233
set_option maxRecDepth 8192
set_option maxHeartbeats 900000000
set_option Elab.async false

private theorem part48_56 : table.Cleared 5 48 56 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part48_57 : table.Cleared 5 48 57 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part49_56 : table.Cleared 5 49 56 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part49_57 : table.Cleared 5 49 57 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part24_28 : table.Cleared 6 24 28 :=
  .split part48_56 part48_57 part49_56 part49_57

private theorem part48_58 : table.Cleared 5 48 58 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part48_59 : table.Cleared 5 48 59 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part49_58 : table.Cleared 5 49 58 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part49_59 : table.Cleared 5 49 59 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part24_29 : table.Cleared 6 24 29 :=
  .split part48_58 part48_59 part49_58 part49_59

private theorem part25_28 : table.Cleared 6 25 28 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part25_29 : table.Cleared 6 25 29 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part12_14 : table.Cleared 7 12 14 :=
  .split part24_28 part24_29 part25_28 part25_29

private theorem part12_15 : table.Cleared 7 12 15 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part13_14 : table.Cleared 7 13 14 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part13_15 : table.Cleared 7 13 15 :=
  Ledger.sweep_sound (by decide +kernel)

theorem quad6_7 : table.Cleared 8 6 7 :=
  .split part12_14 part12_15 part13_14 part13_15

end ElevenPilot.Pressure.Soft233
