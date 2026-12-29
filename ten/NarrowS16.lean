module

public import AutoCert

@[expose] public section
namespace AutoPilot.NarrowS16

def t0 : KDTree := .drop
theorem p0 : checkTree 0 ⟨419430400000,838860800000,0,838860800000⟩ t0 = true := by decide +kernel

def shardTree : KDTree := t0
theorem shardOk : checkTree 0 ⟨419430400000,838860800000,0,838860800000⟩ shardTree = true := p0
end AutoPilot.NarrowS16
