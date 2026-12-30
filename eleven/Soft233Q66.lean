module
public import Soft233Data

@[expose] public section

/- Adaptive outer subdivisions bound memory per kernel check.
   Each leaf uses the original verified sweep. -/
namespace ElevenPilot.Pressure.Soft233
set_option maxRecDepth 8192
set_option maxHeartbeats 900000000
set_option Elab.async false

private theorem part24_24 : table.Cleared 6 24 24 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part24_25 : table.Cleared 6 24 25 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part25_24 : table.Cleared 6 25 24 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part25_25 : table.Cleared 6 25 25 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part12_12 : table.Cleared 7 12 12 :=
  .split part24_24 part24_25 part25_24 part25_25

private theorem part48_52 : table.Cleared 5 48 52 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part48_53 : table.Cleared 5 48 53 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part49_52 : table.Cleared 5 49 52 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part49_53 : table.Cleared 5 49 53 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part24_26 : table.Cleared 6 24 26 :=
  .split part48_52 part48_53 part49_52 part49_53

private theorem part48_54 : table.Cleared 5 48 54 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part48_55 : table.Cleared 5 48 55 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part49_54 : table.Cleared 5 49 54 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part98_110 : table.Cleared 4 98 110 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part98_111 : table.Cleared 4 98 111 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part99_110 : table.Cleared 4 99 110 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part99_111 : table.Cleared 4 99 111 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part49_55 : table.Cleared 5 49 55 :=
  .split part98_110 part98_111 part99_110 part99_111

private theorem part24_27 : table.Cleared 6 24 27 :=
  .split part48_54 part48_55 part49_54 part49_55

private theorem part25_26 : table.Cleared 6 25 26 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part25_27 : table.Cleared 6 25 27 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part12_13 : table.Cleared 7 12 13 :=
  .split part24_26 part24_27 part25_26 part25_27

private theorem part13_12 : table.Cleared 7 13 12 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part13_13 : table.Cleared 7 13 13 :=
  Ledger.sweep_sound (by decide +kernel)

theorem quad6_6 : table.Cleared 8 6 6 :=
  .split part12_12 part12_13 part13_12 part13_13

end ElevenPilot.Pressure.Soft233
