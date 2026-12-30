module
public import Pressure224Data

@[expose] public section

/- Adaptive outer subdivisions bound memory per kernel check.
   Each leaf uses the original verified sweep. -/
namespace ElevenPilot.Pressure.Pressure224
set_option maxRecDepth 8192
set_option maxHeartbeats 900000000
set_option Elab.async false

private theorem part16_28 : table.Cleared 7 16 28 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part16_29 : table.Cleared 7 16 29 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part17_28 : table.Cleared 7 17 28 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part17_29 : table.Cleared 7 17 29 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part8_14 : table.Cleared 8 8 14 :=
  .split part16_28 part16_29 part17_28 part17_29

private theorem part8_15 : table.Cleared 8 8 15 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part144_224 : table.Cleared 4 144 224 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part144_225 : table.Cleared 4 144 225 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part145_224 : table.Cleared 4 145 224 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part145_225 : table.Cleared 4 145 225 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part72_112 : table.Cleared 5 72 112 :=
  .split part144_224 part144_225 part145_224 part145_225

private theorem part144_226 : table.Cleared 4 144 226 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part144_227 : table.Cleared 4 144 227 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part145_226 : table.Cleared 4 145 226 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part145_227 : table.Cleared 4 145 227 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part72_113 : table.Cleared 5 72 113 :=
  .split part144_226 part144_227 part145_226 part145_227

private theorem part146_224 : table.Cleared 4 146 224 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part146_225 : table.Cleared 4 146 225 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part147_224 : table.Cleared 4 147 224 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part147_225 : table.Cleared 4 147 225 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part73_112 : table.Cleared 5 73 112 :=
  .split part146_224 part146_225 part147_224 part147_225

private theorem part73_113 : table.Cleared 5 73 113 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part36_56 : table.Cleared 6 36 56 :=
  .split part72_112 part72_113 part73_112 part73_113

private theorem part72_114 : table.Cleared 5 72 114 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part72_115 : table.Cleared 5 72 115 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part73_114 : table.Cleared 5 73 114 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part73_115 : table.Cleared 5 73 115 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part36_57 : table.Cleared 6 36 57 :=
  .split part72_114 part72_115 part73_114 part73_115

private theorem part148_224 : table.Cleared 4 148 224 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part148_225 : table.Cleared 4 148 225 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part149_224 : table.Cleared 4 149 224 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part149_225 : table.Cleared 4 149 225 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part74_112 : table.Cleared 5 74 112 :=
  .split part148_224 part148_225 part149_224 part149_225

private theorem part74_113 : table.Cleared 5 74 113 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part150_224 : table.Cleared 4 150 224 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part150_225 : table.Cleared 4 150 225 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part151_224 : table.Cleared 4 151 224 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part151_225 : table.Cleared 4 151 225 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part75_112 : table.Cleared 5 75 112 :=
  .split part150_224 part150_225 part151_224 part151_225

private theorem part75_113 : table.Cleared 5 75 113 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part37_56 : table.Cleared 6 37 56 :=
  .split part74_112 part74_113 part75_112 part75_113

private theorem part37_57 : table.Cleared 6 37 57 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part18_28 : table.Cleared 7 18 28 :=
  .split part36_56 part36_57 part37_56 part37_57

private theorem part18_29 : table.Cleared 7 18 29 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part152_224 : table.Cleared 4 152 224 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part152_225 : table.Cleared 4 152 225 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part153_224 : table.Cleared 4 153 224 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part153_225 : table.Cleared 4 153 225 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part76_112 : table.Cleared 5 76 112 :=
  .split part152_224 part152_225 part153_224 part153_225

private theorem part76_113 : table.Cleared 5 76 113 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part77_112 : table.Cleared 5 77 112 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part77_113 : table.Cleared 5 77 113 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part38_56 : table.Cleared 6 38 56 :=
  .split part76_112 part76_113 part77_112 part77_113

private theorem part38_57 : table.Cleared 6 38 57 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part39_56 : table.Cleared 6 39 56 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part39_57 : table.Cleared 6 39 57 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part19_28 : table.Cleared 7 19 28 :=
  .split part38_56 part38_57 part39_56 part39_57

private theorem part19_29 : table.Cleared 7 19 29 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part9_14 : table.Cleared 8 9 14 :=
  .split part18_28 part18_29 part19_28 part19_29

private theorem part9_15 : table.Cleared 8 9 15 :=
  Ledger.sweep_sound (by decide +kernel)

theorem quad4_7 : table.Cleared 9 4 7 :=
  .split part8_14 part8_15 part9_14 part9_15

end ElevenPilot.Pressure.Pressure224
