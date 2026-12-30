module
public import Out233Data

@[expose] public section

/- Adaptive outer subdivisions bound memory per kernel check.
   Each leaf uses the original verified sweep. -/
namespace ElevenPilot.Pressure.Out233
set_option maxRecDepth 8192
set_option maxHeartbeats 900000000
set_option Elab.async false

private theorem part6_4 : table.Cleared 8 6 4 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part12_10 : table.Cleared 7 12 10 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part12_11 : table.Cleared 7 12 11 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part13_10 : table.Cleared 7 13 10 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part26_22 : table.Cleared 6 26 22 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part26_23 : table.Cleared 6 26 23 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part27_22 : table.Cleared 6 27 22 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part27_23 : table.Cleared 6 27 23 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part13_11 : table.Cleared 7 13 11 :=
  .split part26_22 part26_23 part27_22 part27_23

private theorem part6_5 : table.Cleared 8 6 5 :=
  .split part12_10 part12_11 part13_10 part13_11

private theorem part7_4 : table.Cleared 8 7 4 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part7_5 : table.Cleared 8 7 5 :=
  Ledger.sweep_sound (by decide +kernel)

theorem quad3_2 : table.Cleared 9 3 2 :=
  .split part6_4 part6_5 part7_4 part7_5

end ElevenPilot.Pressure.Out233
