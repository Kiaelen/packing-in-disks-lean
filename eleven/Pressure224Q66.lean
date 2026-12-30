module
public import Pressure224Data

@[expose] public section

/- Adaptive outer subdivisions bound memory per kernel check.
   Each leaf uses the original verified sweep. -/
namespace ElevenPilot.Pressure.Pressure224
set_option maxRecDepth 8192
set_option maxHeartbeats 900000000
set_option Elab.async false

private theorem part12_12 : table.Cleared 8 12 12 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part48_52 : table.Cleared 6 48 52 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part192_212 : table.Cleared 4 192 212 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part192_213 : table.Cleared 4 192 213 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part193_212 : table.Cleared 4 193 212 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part193_213 : table.Cleared 4 193 213 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part96_106 : table.Cleared 5 96 106 :=
  .split part192_212 part192_213 part193_212 part193_213

private theorem part96_107 : table.Cleared 5 96 107 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part97_106 : table.Cleared 5 97 106 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part97_107 : table.Cleared 5 97 107 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part48_53 : table.Cleared 6 48 53 :=
  .split part96_106 part96_107 part97_106 part97_107

private theorem part49_52 : table.Cleared 6 49 52 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part49_53 : table.Cleared 6 49 53 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part24_26 : table.Cleared 7 24 26 :=
  .split part48_52 part48_53 part49_52 part49_53

private theorem part48_54 : table.Cleared 6 48 54 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part48_55 : table.Cleared 6 48 55 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part49_54 : table.Cleared 6 49 54 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part49_55 : table.Cleared 6 49 55 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part24_27 : table.Cleared 7 24 27 :=
  .split part48_54 part48_55 part49_54 part49_55

private theorem part25_26 : table.Cleared 7 25 26 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part25_27 : table.Cleared 7 25 27 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part12_13 : table.Cleared 8 12 13 :=
  .split part24_26 part24_27 part25_26 part25_27

private theorem part13_12 : table.Cleared 8 13 12 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part13_13 : table.Cleared 8 13 13 :=
  Ledger.sweep_sound (by decide +kernel)

theorem quad6_6 : table.Cleared 9 6 6 :=
  .split part12_12 part12_13 part13_12 part13_13

end ElevenPilot.Pressure.Pressure224
