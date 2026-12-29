module

public import AutoCert

@[expose] public section
namespace AutoPilot.NarrowS6

def t0 : KDTree := (.splitY (.splitX .drop (.splitX .drop (.splitY (.splitY (.splitX .drop (.splitX .drop (.splitY (.splitX .drop (.splitY (.splitX .drop (.arc [⟨0,535,6433,0,0,0,0,0,0⟩,⟨1,357,6433,0,0,0,0,0,0⟩,⟨2,119,6433,0,0,0,0,0,0⟩,⟨3,72,6433,0,0,0,0,0,0⟩,⟨4,69,6433,0,0,0,0,0,0⟩,⟨5,66,6433,0,0,0,0,0,0⟩,⟨6,513,6433,0,0,0,0,0,0⟩,⟨7,1247,5294,0,0,0,0,0,0⟩,⟨8,1749,4757,0,0,0,0,0,0⟩,⟨9,1976,4520,0,0,0,0,0,0⟩,⟨10,2316,4169,0,0,0,0,0,0⟩])) .drop)) .drop))) .drop) .drop))) .drop)
theorem p0 : checkTree 0 ⟨0,209715200000,209715200000,419430400000⟩ t0 = true := by decide +kernel

def shardTree : KDTree := t0
theorem shardOk : checkTree 0 ⟨0,209715200000,209715200000,419430400000⟩ shardTree = true := p0
end AutoPilot.NarrowS6
