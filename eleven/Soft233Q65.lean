module
public import Soft233Data

@[expose] public section

/- Adaptive outer subdivisions bound memory per kernel check.
   Each leaf uses the original verified sweep. -/
namespace ElevenPilot.Pressure.Soft233
set_option maxRecDepth 8192
set_option maxHeartbeats 900000000
set_option Elab.async false

private theorem part24_20 : table.Cleared 6 24 20 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part24_21 : table.Cleared 6 24 21 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part50_40 : table.Cleared 5 50 40 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part50_41 : table.Cleared 5 50 41 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part51_40 : table.Cleared 5 51 40 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part51_41 : table.Cleared 5 51 41 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part25_20 : table.Cleared 6 25 20 :=
  .split part50_40 part50_41 part51_40 part51_41

private theorem part50_42 : table.Cleared 5 50 42 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part50_43 : table.Cleared 5 50 43 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part51_42 : table.Cleared 5 51 42 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part51_43 : table.Cleared 5 51 43 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part25_21 : table.Cleared 6 25 21 :=
  .split part50_42 part50_43 part51_42 part51_43

private theorem part12_10 : table.Cleared 7 12 10 :=
  .split part24_20 part24_21 part25_20 part25_21

private theorem part12_11 : table.Cleared 7 12 11 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part13_10 : table.Cleared 7 13 10 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part13_11 : table.Cleared 7 13 11 :=
  Ledger.sweep_sound (by decide +kernel)

theorem quad6_5 : table.Cleared 8 6 5 :=
  .split part12_10 part12_11 part13_10 part13_11

end ElevenPilot.Pressure.Soft233
