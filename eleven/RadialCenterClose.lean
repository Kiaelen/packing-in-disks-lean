module

public import CenterRules

@[expose] public section
namespace ElevenPilot.CenterClose

def subT0 : KDTree := (.splitX (.splitY (.splitX (.splitY (.splitX (.splitY (.arc [⟨1,0,157079,0,157079,0,157079,0,157079⟩]) (.splitX .drop .drop)) (.splitY (.splitX (.splitY (.splitX (.splitY (.splitX (.splitY (.splitX (.splitY (.splitX (.splitY (.splitX (.splitY (.splitX (.splitY (.splitX (.arc [⟨1,0,157079,8842,157079,8842,157079,0,157079⟩]) .drop) .drop) .drop) .drop) .drop) .drop) .drop) .drop) .drop) .drop) .drop) .drop) .drop) .drop) .drop) .drop)) .drop) .drop) .drop) .drop)
theorem subP0 : checkTree kCenterClose ⟨0,838860800000,0,838860800000⟩ subT0 = true := by decide +kernel

theorem proved : ∀ x y : ℝ, RealDomain kCenterClose x y → (kCenterClose.target : ℝ) * (2 * Real.pi) ≤ weightedMeasure kCenterClose.sch x y :=
  cover_domain kCenterClose subT0 subP0

end ElevenPilot.CenterClose
