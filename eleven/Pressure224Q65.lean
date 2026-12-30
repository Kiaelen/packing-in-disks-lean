module
public import Pressure224Data

@[expose] public section

/- Adaptive outer subdivisions bound memory per kernel check.
   Each leaf uses the original verified sweep. -/
namespace ElevenPilot.Pressure.Pressure224
set_option maxRecDepth 8192
set_option maxHeartbeats 900000000
set_option Elab.async false

private theorem part48_40 : table.Cleared 6 48 40 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part48_41 : table.Cleared 6 48 41 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part49_40 : table.Cleared 6 49 40 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part98_82 : table.Cleared 5 98 82 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part98_83 : table.Cleared 5 98 83 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part99_82 : table.Cleared 5 99 82 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part99_83 : table.Cleared 5 99 83 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part49_41 : table.Cleared 6 49 41 :=
  .split part98_82 part98_83 part99_82 part99_83

private theorem part24_20 : table.Cleared 7 24 20 :=
  .split part48_40 part48_41 part49_40 part49_41

private theorem part48_42 : table.Cleared 6 48 42 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part48_43 : table.Cleared 6 48 43 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part49_42 : table.Cleared 6 49 42 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part49_43 : table.Cleared 6 49 43 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part24_21 : table.Cleared 7 24 21 :=
  .split part48_42 part48_43 part49_42 part49_43

private theorem part100_80 : table.Cleared 5 100 80 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part100_81 : table.Cleared 5 100 81 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part101_80 : table.Cleared 5 101 80 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part101_81 : table.Cleared 5 101 81 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part50_40 : table.Cleared 6 50 40 :=
  .split part100_80 part100_81 part101_80 part101_81

private theorem part50_41 : table.Cleared 6 50 41 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part51_40 : table.Cleared 6 51 40 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part51_41 : table.Cleared 6 51 41 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part25_20 : table.Cleared 7 25 20 :=
  .split part50_40 part50_41 part51_40 part51_41

private theorem part25_21 : table.Cleared 7 25 21 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part12_10 : table.Cleared 8 12 10 :=
  .split part24_20 part24_21 part25_20 part25_21

private theorem part12_11 : table.Cleared 8 12 11 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part26_20 : table.Cleared 7 26 20 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part26_21 : table.Cleared 7 26 21 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part27_20 : table.Cleared 7 27 20 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part27_21 : table.Cleared 7 27 21 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part13_10 : table.Cleared 8 13 10 :=
  .split part26_20 part26_21 part27_20 part27_21

private theorem part26_22 : table.Cleared 7 26 22 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part26_23 : table.Cleared 7 26 23 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part27_22 : table.Cleared 7 27 22 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part27_23 : table.Cleared 7 27 23 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part13_11 : table.Cleared 8 13 11 :=
  .split part26_22 part26_23 part27_22 part27_23

theorem quad6_5 : table.Cleared 9 6 5 :=
  .split part12_10 part12_11 part13_10 part13_11

end ElevenPilot.Pressure.Pressure224
