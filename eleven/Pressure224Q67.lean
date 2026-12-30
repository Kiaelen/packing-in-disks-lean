module
public import Pressure224Data

@[expose] public section

/- Adaptive outer subdivisions bound memory per kernel check.
   Each leaf uses the original verified sweep. -/
namespace ElevenPilot.Pressure.Pressure224
set_option maxRecDepth 8192
set_option maxHeartbeats 900000000
set_option Elab.async false

private theorem part24_28 : table.Cleared 7 24 28 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part24_29 : table.Cleared 7 24 29 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part25_28 : table.Cleared 7 25 28 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part25_29 : table.Cleared 7 25 29 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part12_14 : table.Cleared 8 12 14 :=
  .split part24_28 part24_29 part25_28 part25_29

private theorem part12_15 : table.Cleared 8 12 15 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part13_14 : table.Cleared 8 13 14 :=
  Ledger.sweep_sound (by decide +kernel)

private theorem part13_15 : table.Cleared 8 13 15 :=
  Ledger.sweep_sound (by decide +kernel)

theorem quad6_7 : table.Cleared 9 6 7 :=
  .split part12_14 part12_15 part13_14 part13_15

end ElevenPilot.Pressure.Pressure224
