module
public import Pressure224Data

@[expose] public section

/- Adaptive outer subdivisions bound memory per kernel check.
   Each leaf uses the original verified sweep. -/
namespace ElevenPilot.Pressure.Pressure224
set_option maxRecDepth 8192
set_option maxHeartbeats 900000000
set_option Elab.async false

private theorem part8_12 : table.Cleared 8 8 12 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part8_13 : table.Cleared 8 8 13 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part36_48 : table.Cleared 6 36 48 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part36_49 : table.Cleared 6 36 49 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part74_96 : table.Cleared 5 74 96 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part74_97 : table.Cleared 5 74 97 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part75_96 : table.Cleared 5 75 96 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part75_97 : table.Cleared 5 75 97 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part37_48 : table.Cleared 6 37 48 :=
  .split part74_96 part74_97 part75_96 part75_97

private theorem part37_49 : table.Cleared 6 37 49 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part18_24 : table.Cleared 7 18 24 :=
  .split part36_48 part36_49 part37_48 part37_49

private theorem part18_25 : table.Cleared 7 18 25 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part19_24 : table.Cleared 7 19 24 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part38_50 : table.Cleared 6 38 50 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part38_51 : table.Cleared 6 38 51 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part39_50 : table.Cleared 6 39 50 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part39_51 : table.Cleared 6 39 51 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part19_25 : table.Cleared 7 19 25 :=
  .split part38_50 part38_51 part39_50 part39_51

private theorem part9_12 : table.Cleared 8 9 12 :=
  .split part18_24 part18_25 part19_24 part19_25

private theorem part18_26 : table.Cleared 7 18 26 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part36_54 : table.Cleared 6 36 54 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part72_110 : table.Cleared 5 72 110 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part72_111 : table.Cleared 5 72 111 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part73_110 : table.Cleared 5 73 110 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part73_111 : table.Cleared 5 73 111 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part36_55 : table.Cleared 6 36 55 :=
  .split part72_110 part72_111 part73_110 part73_111

private theorem part37_54 : table.Cleared 6 37 54 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part74_110 : table.Cleared 5 74 110 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part148_222 : table.Cleared 4 148 222 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part148_223 : table.Cleared 4 148 223 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part149_222 : table.Cleared 4 149 222 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part149_223 : table.Cleared 4 149 223 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part74_111 : table.Cleared 5 74 111 :=
  .split part148_222 part148_223 part149_222 part149_223

private theorem part75_110 : table.Cleared 5 75 110 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part150_222 : table.Cleared 4 150 222 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part150_223 : table.Cleared 4 150 223 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part151_222 : table.Cleared 4 151 222 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part151_223 : table.Cleared 4 151 223 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part75_111 : table.Cleared 5 75 111 :=
  .split part150_222 part150_223 part151_222 part151_223

private theorem part37_55 : table.Cleared 6 37 55 :=
  .split part74_110 part74_111 part75_110 part75_111

private theorem part18_27 : table.Cleared 7 18 27 :=
  .split part36_54 part36_55 part37_54 part37_55

private theorem part19_26 : table.Cleared 7 19 26 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part38_54 : table.Cleared 6 38 54 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part76_110 : table.Cleared 5 76 110 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part152_222 : table.Cleared 4 152 222 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part152_223 : table.Cleared 4 152 223 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part153_222 : table.Cleared 4 153 222 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part153_223 : table.Cleared 4 153 223 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part76_111 : table.Cleared 5 76 111 :=
  .split part152_222 part152_223 part153_222 part153_223

private theorem part77_110 : table.Cleared 5 77 110 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part154_222 : table.Cleared 4 154 222 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part154_223 : table.Cleared 4 154 223 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part155_222 : table.Cleared 4 155 222 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part155_223 : table.Cleared 4 155 223 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part77_111 : table.Cleared 5 77 111 :=
  .split part154_222 part154_223 part155_222 part155_223

private theorem part38_55 : table.Cleared 6 38 55 :=
  .split part76_110 part76_111 part77_110 part77_111

private theorem part39_54 : table.Cleared 6 39 54 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part78_110 : table.Cleared 5 78 110 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part156_222 : table.Cleared 4 156 222 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part156_223 : table.Cleared 4 156 223 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part157_222 : table.Cleared 4 157 222 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part157_223 : table.Cleared 4 157 223 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part78_111 : table.Cleared 5 78 111 :=
  .split part156_222 part156_223 part157_222 part157_223

private theorem part79_110 : table.Cleared 5 79 110 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part79_111 : table.Cleared 5 79 111 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part39_55 : table.Cleared 6 39 55 :=
  .split part78_110 part78_111 part79_110 part79_111

private theorem part19_27 : table.Cleared 7 19 27 :=
  .split part38_54 part38_55 part39_54 part39_55

private theorem part9_13 : table.Cleared 8 9 13 :=
  .split part18_26 part18_27 part19_26 part19_27

theorem quad4_6 : table.Cleared 9 4 6 :=
  .split part8_12 part8_13 part9_12 part9_13

end ElevenPilot.Pressure.Pressure224
