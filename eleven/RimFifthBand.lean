module
public import RimFifthView
public import RimFifthData
@[expose] public section

/-! ## The sharper fifth-square strip in either orientation -/
namespace ElevenPilot.Clearing.Fifth
open Real Twelve Pressure Pressure.Rim StarterPanel
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

theorem from_band {q t : Square} {w z : ℝ} (h : Band t q 6)
    (ht : Lead (Ledger.price Soft233.table.terms) t z)
    (hq : Lead (Ledger.price Soft233.table.terms) (mirror q) w)
    (sum : π ≤ t.θ+z+((mirror q).θ+w)+tick 167840)
    (h₄ : Track.Four (h.site 2) (t.θ+z)) : FifthBand (Seam.fifth (h.site 3)) (t.θ+z) := by
  obtain ⟨a,r,he⟩ := h.split_line 2 3 (by decide)
  have hs := sign_unique h ht hq sum he h₄
  have v := focus chart_ok Soft233.checked Soft233.cleared Rim.checked Out233.cleared
    h ht hq sum he hs
  exact verify_sound chart_ok (h.norm 3) (h.outer 3) (h.far 3) v
    (Rim.initial (h.norm 3) (h.outer 3) (h.far 3)) run

end
end ElevenPilot.Clearing.Fifth
