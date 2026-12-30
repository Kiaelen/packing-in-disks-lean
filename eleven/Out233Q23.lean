module
public import Out233Data

@[expose] public section

/- Adaptive outer subdivisions bound memory per kernel check.
   Each leaf uses the original verified sweep. -/
namespace ElevenPilot.Pressure.Out233
set_option maxRecDepth 8192
set_option maxHeartbeats 900000000
set_option Elab.async false

private theorem part8_12 : table.Cleared 7 8 12 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part8_13 : table.Cleared 7 8 13 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part36_48 : table.Cleared 5 36 48 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part36_49 : table.Cleared 5 36 49 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part37_48 : table.Cleared 5 37 48 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part37_49 : table.Cleared 5 37 49 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part18_24 : table.Cleared 6 18 24 :=
  .split part36_48 part36_49 part37_48 part37_49

private theorem part36_50 : table.Cleared 5 36 50 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part36_51 : table.Cleared 5 36 51 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part74_100 : table.Cleared 4 74 100 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part74_101 : table.Cleared 4 74 101 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part75_100 : table.Cleared 4 75 100 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part75_101 : table.Cleared 4 75 101 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part37_50 : table.Cleared 5 37 50 :=
  .split part74_100 part74_101 part75_100 part75_101

private theorem part37_51 : table.Cleared 5 37 51 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part18_25 : table.Cleared 6 18 25 :=
  .split part36_50 part36_51 part37_50 part37_51

private theorem part38_48 : table.Cleared 5 38 48 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part76_98 : table.Cleared 4 76 98 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part76_99 : table.Cleared 4 76 99 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part77_98 : table.Cleared 4 77 98 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part77_99 : table.Cleared 4 77 99 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part38_49 : table.Cleared 5 38 49 :=
  .split part76_98 part76_99 part77_98 part77_99

private theorem part39_48 : table.Cleared 5 39 48 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part39_49 : table.Cleared 5 39 49 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part19_24 : table.Cleared 6 19 24 :=
  .split part38_48 part38_49 part39_48 part39_49

private theorem part38_50 : table.Cleared 5 38 50 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part38_51 : table.Cleared 5 38 51 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part39_50 : table.Cleared 5 39 50 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part39_51 : table.Cleared 5 39 51 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part19_25 : table.Cleared 6 19 25 :=
  .split part38_50 part38_51 part39_50 part39_51

private theorem part9_12 : table.Cleared 7 9 12 :=
  .split part18_24 part18_25 part19_24 part19_25

private theorem part36_52 : table.Cleared 5 36 52 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part36_53 : table.Cleared 5 36 53 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part37_52 : table.Cleared 5 37 52 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part37_53 : table.Cleared 5 37 53 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part18_26 : table.Cleared 6 18 26 :=
  .split part36_52 part36_53 part37_52 part37_53

private theorem part18_27 : table.Cleared 6 18 27 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part19_26 : table.Cleared 6 19 26 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part38_54 : table.Cleared 5 38 54 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part38_55 : table.Cleared 5 38 55 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part39_54 : table.Cleared 5 39 54 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part39_55 : table.Cleared 5 39 55 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part19_27 : table.Cleared 6 19 27 :=
  .split part38_54 part38_55 part39_54 part39_55

private theorem part9_13 : table.Cleared 7 9 13 :=
  .split part18_26 part18_27 part19_26 part19_27

private theorem part4_6 : table.Cleared 8 4 6 :=
  .split part8_12 part8_13 part9_12 part9_13

private theorem part8_14 : table.Cleared 7 8 14 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part8_15 : table.Cleared 7 8 15 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part18_28 : table.Cleared 6 18 28 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part18_29 : table.Cleared 6 18 29 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part38_56 : table.Cleared 5 38 56 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part38_57 : table.Cleared 5 38 57 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part39_56 : table.Cleared 5 39 56 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part39_57 : table.Cleared 5 39 57 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part19_28 : table.Cleared 6 19 28 :=
  .split part38_56 part38_57 part39_56 part39_57

private theorem part38_58 : table.Cleared 5 38 58 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part38_59 : table.Cleared 5 38 59 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part39_58 : table.Cleared 5 39 58 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part39_59 : table.Cleared 5 39 59 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part19_29 : table.Cleared 6 19 29 :=
  .split part38_58 part38_59 part39_58 part39_59

private theorem part9_14 : table.Cleared 7 9 14 :=
  .split part18_28 part18_29 part19_28 part19_29

private theorem part9_15 : table.Cleared 7 9 15 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part4_7 : table.Cleared 8 4 7 :=
  .split part8_14 part8_15 part9_14 part9_15

private theorem part5_6 : table.Cleared 8 5 6 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part20_28 : table.Cleared 6 20 28 :=
  Ledger.sweep_sound (by decide +kernel)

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

private theorem part11_14 : table.Cleared 7 11 14 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part11_15 : table.Cleared 7 11 15 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part5_7 : table.Cleared 8 5 7 :=
  .split part10_14 part10_15 part11_14 part11_15

theorem quad2_3 : table.Cleared 9 2 3 :=
  .split part4_6 part4_7 part5_6 part5_7

end ElevenPilot.Pressure.Out233
