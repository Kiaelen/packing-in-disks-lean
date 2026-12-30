module
public import Pressure224Data

@[expose] public section

/- Adaptive outer subdivisions bound memory per kernel check.
   Each leaf uses the original verified sweep. -/
namespace ElevenPilot.Pressure.Pressure224
set_option maxRecDepth 8192
set_option maxHeartbeats 900000000
set_option Elab.async false

private theorem part40_56 : table.Cleared 6 40 56 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part40_57 : table.Cleared 6 40 57 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part41_56 : table.Cleared 6 41 56 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part41_57 : table.Cleared 6 41 57 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part20_28 : table.Cleared 7 20 28 :=
  .split part40_56 part40_57 part41_56 part41_57

private theorem part20_29 : table.Cleared 7 20 29 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part21_28 : table.Cleared 7 21 28 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part21_29 : table.Cleared 7 21 29 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part10_14 : table.Cleared 8 10 14 :=
  .split part20_28 part20_29 part21_28 part21_29

private theorem part10_15 : table.Cleared 8 10 15 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part44_56 : table.Cleared 6 44 56 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part44_57 : table.Cleared 6 44 57 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part90_112 : table.Cleared 5 90 112 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part90_113 : table.Cleared 5 90 113 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part91_112 : table.Cleared 5 91 112 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part91_113 : table.Cleared 5 91 113 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part45_56 : table.Cleared 6 45 56 :=
  .split part90_112 part90_113 part91_112 part91_113

private theorem part45_57 : table.Cleared 6 45 57 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part22_28 : table.Cleared 7 22 28 :=
  .split part44_56 part44_57 part45_56 part45_57

private theorem part22_29 : table.Cleared 7 22 29 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part46_56 : table.Cleared 6 46 56 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part92_114 : table.Cleared 5 92 114 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part92_115 : table.Cleared 5 92 115 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part93_114 : table.Cleared 5 93 114 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part93_115 : table.Cleared 5 93 115 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part46_57 : table.Cleared 6 46 57 :=
  .split part92_114 part92_115 part93_114 part93_115

private theorem part47_56 : table.Cleared 6 47 56 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part94_114 : table.Cleared 5 94 114 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part94_115 : table.Cleared 5 94 115 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part95_114 : table.Cleared 5 95 114 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part95_115 : table.Cleared 5 95 115 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part47_57 : table.Cleared 6 47 57 :=
  .split part94_114 part94_115 part95_114 part95_115

private theorem part23_28 : table.Cleared 7 23 28 :=
  .split part46_56 part46_57 part47_56 part47_57

private theorem part46_58 : table.Cleared 6 46 58 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part46_59 : table.Cleared 6 46 59 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part94_116 : table.Cleared 5 94 116 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part94_117 : table.Cleared 5 94 117 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part190_232 : table.Cleared 4 190 232 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part190_233 : table.Cleared 4 190 233 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part191_232 : table.Cleared 4 191 232 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part191_233 : table.Cleared 4 191 233 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part95_116 : table.Cleared 5 95 116 :=
  .split part190_232 part190_233 part191_232 part191_233

private theorem part190_234 : table.Cleared 4 190 234 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part190_235 : table.Cleared 4 190 235 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part191_234 : table.Cleared 4 191 234 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part191_235 : table.Cleared 4 191 235 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part95_117 : table.Cleared 5 95 117 :=
  .split part190_234 part190_235 part191_234 part191_235

private theorem part47_58 : table.Cleared 6 47 58 :=
  .split part94_116 part94_117 part95_116 part95_117

private theorem part94_118 : table.Cleared 5 94 118 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part94_119 : table.Cleared 5 94 119 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part190_236 : table.Cleared 4 190 236 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part190_237 : table.Cleared 4 190 237 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part191_236 : table.Cleared 4 191 236 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part191_237 : table.Cleared 4 191 237 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part95_118 : table.Cleared 5 95 118 :=
  .split part190_236 part190_237 part191_236 part191_237

private theorem part95_119 : table.Cleared 5 95 119 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part47_59 : table.Cleared 6 47 59 :=
  .split part94_118 part94_119 part95_118 part95_119

private theorem part23_29 : table.Cleared 7 23 29 :=
  .split part46_58 part46_59 part47_58 part47_59

private theorem part11_14 : table.Cleared 8 11 14 :=
  .split part22_28 part22_29 part23_28 part23_29

private theorem part11_15 : table.Cleared 8 11 15 :=
  Ledger.sweep_sound (by decide +kernel)

theorem quad5_7 : table.Cleared 9 5 7 :=
  .split part10_14 part10_15 part11_14 part11_15

end ElevenPilot.Pressure.Pressure224
