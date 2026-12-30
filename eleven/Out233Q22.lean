module
public import Out233Data

@[expose] public section

/- Adaptive outer subdivisions bound memory per kernel check.
   Each leaf uses the original verified sweep. -/
namespace ElevenPilot.Pressure.Out233
set_option maxRecDepth 8192
set_option maxHeartbeats 900000000
set_option Elab.async false

private theorem part4_4 : table.Cleared 8 4 4 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part8_10 : table.Cleared 7 8 10 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part8_11 : table.Cleared 7 8 11 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part9_10 : table.Cleared 7 9 10 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part18_22 : table.Cleared 6 18 22 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part18_23 : table.Cleared 6 18 23 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part19_22 : table.Cleared 6 19 22 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part38_46 : table.Cleared 5 38 46 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part38_47 : table.Cleared 5 38 47 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part39_46 : table.Cleared 5 39 46 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part39_47 : table.Cleared 5 39 47 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part19_23 : table.Cleared 6 19 23 :=
  .split part38_46 part38_47 part39_46 part39_47

private theorem part9_11 : table.Cleared 7 9 11 :=
  .split part18_22 part18_23 part19_22 part19_23

private theorem part4_5 : table.Cleared 8 4 5 :=
  .split part8_10 part8_11 part9_10 part9_11

private theorem part5_4 : table.Cleared 8 5 4 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part10_10 : table.Cleared 7 10 10 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part20_22 : table.Cleared 6 20 22 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part20_23 : table.Cleared 6 20 23 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part21_22 : table.Cleared 6 21 22 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part21_23 : table.Cleared 6 21 23 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part10_11 : table.Cleared 7 10 11 :=
  .split part20_22 part20_23 part21_22 part21_23

private theorem part11_10 : table.Cleared 7 11 10 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part11_11 : table.Cleared 7 11 11 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part5_5 : table.Cleared 8 5 5 :=
  .split part10_10 part10_11 part11_10 part11_11

theorem quad2_2 : table.Cleared 9 2 2 :=
  .split part4_4 part4_5 part5_4 part5_5

end ElevenPilot.Pressure.Out233
