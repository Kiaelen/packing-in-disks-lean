module
public import Pressure224Data

@[expose] public section

/- Adaptive outer subdivisions bound memory per kernel check.
   Each leaf uses the original verified sweep. -/
namespace ElevenPilot.Pressure.Pressure224
set_option maxRecDepth 8192
set_option maxHeartbeats 900000000
set_option Elab.async false

private theorem part20_24 : table.Cleared 7 20 24 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part40_50 : table.Cleared 6 40 50 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part80_102 : table.Cleared 5 80 102 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part80_103 : table.Cleared 5 80 103 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part81_102 : table.Cleared 5 81 102 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part81_103 : table.Cleared 5 81 103 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part40_51 : table.Cleared 6 40 51 :=
  .split part80_102 part80_103 part81_102 part81_103

private theorem part41_50 : table.Cleared 6 41 50 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part41_51 : table.Cleared 6 41 51 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part20_25 : table.Cleared 7 20 25 :=
  .split part40_50 part40_51 part41_50 part41_51

private theorem part21_24 : table.Cleared 7 21 24 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part21_25 : table.Cleared 7 21 25 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part10_12 : table.Cleared 8 10 12 :=
  .split part20_24 part20_25 part21_24 part21_25

private theorem part40_52 : table.Cleared 6 40 52 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part40_53 : table.Cleared 6 40 53 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part82_104 : table.Cleared 5 82 104 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part82_105 : table.Cleared 5 82 105 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part83_104 : table.Cleared 5 83 104 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part83_105 : table.Cleared 5 83 105 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part41_52 : table.Cleared 6 41 52 :=
  .split part82_104 part82_105 part83_104 part83_105

private theorem part41_53 : table.Cleared 6 41 53 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part20_26 : table.Cleared 7 20 26 :=
  .split part40_52 part40_53 part41_52 part41_53

private theorem part40_54 : table.Cleared 6 40 54 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part80_110 : table.Cleared 5 80 110 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part80_111 : table.Cleared 5 80 111 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part81_110 : table.Cleared 5 81 110 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part81_111 : table.Cleared 5 81 111 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part40_55 : table.Cleared 6 40 55 :=
  .split part80_110 part80_111 part81_110 part81_111

private theorem part41_54 : table.Cleared 6 41 54 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part82_110 : table.Cleared 5 82 110 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part82_111 : table.Cleared 5 82 111 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part83_110 : table.Cleared 5 83 110 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part83_111 : table.Cleared 5 83 111 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part41_55 : table.Cleared 6 41 55 :=
  .split part82_110 part82_111 part83_110 part83_111

private theorem part20_27 : table.Cleared 7 20 27 :=
  .split part40_54 part40_55 part41_54 part41_55

private theorem part42_52 : table.Cleared 6 42 52 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part42_53 : table.Cleared 6 42 53 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part43_52 : table.Cleared 6 43 52 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part43_53 : table.Cleared 6 43 53 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part21_26 : table.Cleared 7 21 26 :=
  .split part42_52 part42_53 part43_52 part43_53

private theorem part84_108 : table.Cleared 5 84 108 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part168_218 : table.Cleared 4 168 218 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part168_219 : table.Cleared 4 168 219 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part169_218 : table.Cleared 4 169 218 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part169_219 : table.Cleared 4 169 219 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part84_109 : table.Cleared 5 84 109 :=
  .split part168_218 part168_219 part169_218 part169_219

private theorem part85_108 : table.Cleared 5 85 108 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part170_218 : table.Cleared 4 170 218 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part170_219 : table.Cleared 4 170 219 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part171_218 : table.Cleared 4 171 218 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part171_219 : table.Cleared 4 171 219 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part85_109 : table.Cleared 5 85 109 :=
  .split part170_218 part170_219 part171_218 part171_219

private theorem part42_54 : table.Cleared 6 42 54 :=
  .split part84_108 part84_109 part85_108 part85_109

private theorem part168_220 : table.Cleared 4 168 220 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part168_221 : table.Cleared 4 168 221 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part169_220 : table.Cleared 4 169 220 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part169_221 : table.Cleared 4 169 221 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part84_110 : table.Cleared 5 84 110 :=
  .split part168_220 part168_221 part169_220 part169_221

private theorem part84_111 : table.Cleared 5 84 111 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part170_220 : table.Cleared 4 170 220 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part170_221 : table.Cleared 4 170 221 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part171_220 : table.Cleared 4 171 220 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part171_221 : table.Cleared 4 171 221 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part85_110 : table.Cleared 5 85 110 :=
  .split part170_220 part170_221 part171_220 part171_221

private theorem part85_111 : table.Cleared 5 85 111 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part42_55 : table.Cleared 6 42 55 :=
  .split part84_110 part84_111 part85_110 part85_111

private theorem part172_216 : table.Cleared 4 172 216 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part172_217 : table.Cleared 4 172 217 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part173_216 : table.Cleared 4 173 216 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part173_217 : table.Cleared 4 173 217 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part86_108 : table.Cleared 5 86 108 :=
  .split part172_216 part172_217 part173_216 part173_217

private theorem part172_218 : table.Cleared 4 172 218 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part172_219 : table.Cleared 4 172 219 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part173_218 : table.Cleared 4 173 218 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part173_219 : table.Cleared 4 173 219 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part86_109 : table.Cleared 5 86 109 :=
  .split part172_218 part172_219 part173_218 part173_219

private theorem part87_108 : table.Cleared 5 87 108 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part87_109 : table.Cleared 5 87 109 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part43_54 : table.Cleared 6 43 54 :=
  .split part86_108 part86_109 part87_108 part87_109

private theorem part172_220 : table.Cleared 4 172 220 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part172_221 : table.Cleared 4 172 221 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part173_220 : table.Cleared 4 173 220 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part173_221 : table.Cleared 4 173 221 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part86_110 : table.Cleared 5 86 110 :=
  .split part172_220 part172_221 part173_220 part173_221

private theorem part86_111 : table.Cleared 5 86 111 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part87_110 : table.Cleared 5 87 110 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part87_111 : table.Cleared 5 87 111 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part43_55 : table.Cleared 6 43 55 :=
  .split part86_110 part86_111 part87_110 part87_111

private theorem part21_27 : table.Cleared 7 21 27 :=
  .split part42_54 part42_55 part43_54 part43_55

private theorem part10_13 : table.Cleared 8 10 13 :=
  .split part20_26 part20_27 part21_26 part21_27

private theorem part11_12 : table.Cleared 8 11 12 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part22_26 : table.Cleared 7 22 26 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part44_54 : table.Cleared 6 44 54 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part88_110 : table.Cleared 5 88 110 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part88_111 : table.Cleared 5 88 111 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part89_110 : table.Cleared 5 89 110 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part89_111 : table.Cleared 5 89 111 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part44_55 : table.Cleared 6 44 55 :=
  .split part88_110 part88_111 part89_110 part89_111

private theorem part45_54 : table.Cleared 6 45 54 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part45_55 : table.Cleared 6 45 55 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part22_27 : table.Cleared 7 22 27 :=
  .split part44_54 part44_55 part45_54 part45_55

private theorem part23_26 : table.Cleared 7 23 26 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part23_27 : table.Cleared 7 23 27 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part11_13 : table.Cleared 8 11 13 :=
  .split part22_26 part22_27 part23_26 part23_27

theorem quad5_6 : table.Cleared 9 5 6 :=
  .split part10_12 part10_13 part11_12 part11_13

end ElevenPilot.Pressure.Pressure224
