module
public import Pressure224Data

@[expose] public section

/- Adaptive outer subdivisions bound memory per kernel check.
   Each leaf uses the original verified sweep. -/
namespace ElevenPilot.Pressure.Pressure224
set_option maxRecDepth 8192
set_option maxHeartbeats 900000000
set_option Elab.async false

private theorem part14_10 : table.Cleared 8 14 10 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part28_22 : table.Cleared 7 28 22 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part28_23 : table.Cleared 7 28 23 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part58_44 : table.Cleared 6 58 44 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part58_45 : table.Cleared 6 58 45 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part59_44 : table.Cleared 6 59 44 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part59_45 : table.Cleared 6 59 45 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part29_22 : table.Cleared 7 29 22 :=
  .split part58_44 part58_45 part59_44 part59_45

private theorem part58_46 : table.Cleared 6 58 46 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part58_47 : table.Cleared 6 58 47 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part118_92 : table.Cleared 5 118 92 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part118_93 : table.Cleared 5 118 93 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part119_92 : table.Cleared 5 119 92 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part119_93 : table.Cleared 5 119 93 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part59_46 : table.Cleared 6 59 46 :=
  .split part118_92 part118_93 part119_92 part119_93

private theorem part59_47 : table.Cleared 6 59 47 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part29_23 : table.Cleared 7 29 23 :=
  .split part58_46 part58_47 part59_46 part59_47

private theorem part14_11 : table.Cleared 8 14 11 :=
  .split part28_22 part28_23 part29_22 part29_23

private theorem part15_10 : table.Cleared 8 15 10 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part30_22 : table.Cleared 7 30 22 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part60_46 : table.Cleared 6 60 46 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part60_47 : table.Cleared 6 60 47 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part61_46 : table.Cleared 6 61 46 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part61_47 : table.Cleared 6 61 47 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part30_23 : table.Cleared 7 30 23 :=
  .split part60_46 part60_47 part61_46 part61_47

private theorem part31_22 : table.Cleared 7 31 22 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part31_23 : table.Cleared 7 31 23 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part15_11 : table.Cleared 8 15 11 :=
  .split part30_22 part30_23 part31_22 part31_23

theorem quad7_5 : table.Cleared 9 7 5 :=
  .split part14_10 part14_11 part15_10 part15_11

end ElevenPilot.Pressure.Pressure224
