module
public import Pressure224Data

@[expose] public section

/- Adaptive outer subdivisions bound memory per kernel check.
   Each leaf uses the original verified sweep. -/
namespace ElevenPilot.Pressure.Pressure224
set_option maxRecDepth 8192
set_option maxHeartbeats 900000000
set_option Elab.async false

private theorem part12_8 : table.Cleared 8 12 8 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part24_18 : table.Cleared 7 24 18 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part24_19 : table.Cleared 7 24 19 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part25_18 : table.Cleared 7 25 18 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part50_38 : table.Cleared 6 50 38 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part100_78 : table.Cleared 5 100 78 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part100_79 : table.Cleared 5 100 79 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part101_78 : table.Cleared 5 101 78 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part101_79 : table.Cleared 5 101 79 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part50_39 : table.Cleared 6 50 39 :=
  .split part100_78 part100_79 part101_78 part101_79

private theorem part51_38 : table.Cleared 6 51 38 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part51_39 : table.Cleared 6 51 39 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part25_19 : table.Cleared 7 25 19 :=
  .split part50_38 part50_39 part51_38 part51_39

private theorem part12_9 : table.Cleared 8 12 9 :=
  .split part24_18 part24_19 part25_18 part25_19

private theorem part13_8 : table.Cleared 8 13 8 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part13_9 : table.Cleared 8 13 9 :=
  Ledger.sweep_sound (by decide +kernel)

theorem quad6_4 : table.Cleared 9 6 4 :=
  .split part12_8 part12_9 part13_8 part13_9

end ElevenPilot.Pressure.Pressure224
