module

public import AutoCert

@[expose] public section
namespace AutoPilot.NarrowS15

def t0 : KDTree := (.splitX .drop .drop)
theorem p0 : checkTree 0 ⟨0,419430400000,419430400000,838860800000⟩ t0 = true := by decide +kernel

def shardTree : KDTree := t0
theorem shardOk : checkTree 0 ⟨0,419430400000,419430400000,838860800000⟩ shardTree = true := p0
end AutoPilot.NarrowS15
