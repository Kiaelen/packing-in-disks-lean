module

public import TwelvePort.CasesA000
public import TwelvePort.CasesA001
public import TwelvePort.CasesA002
public import TwelvePort.CasesA003
public import TwelvePort.CasesA004
public import TwelvePort.CasesA005
public import TwelvePort.CasesA006
public import TwelvePort.CasesA007
public import TwelvePort.CasesA008

@[expose] public section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

-- ProofA.lean
section
namespace Twelve.Ang
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

private theorem linkA15 : Checked nodeA ⟨4200000000000000,6300000000000000,0,5450000000000000⟩ := .cutX 5250000000000000 treeA3_1 treeA5_2
private theorem linkA16 : Checked nodeA ⟨4200000000000000,6300000000000000,0,10900000000000000⟩ := .cutY 5450000000000000 linkA15 treeA1_2
private theorem linkA17 : Checked nodeA ⟨6300000000000000,8400000000000000,0,10900000000000000⟩ := .cutY 5450000000000000 treeA0_1 treeA5_1
private theorem linkA18 : Checked nodeA ⟨4200000000000000,8400000000000000,0,10900000000000000⟩ := .cutX 6300000000000000 linkA16 linkA17
private theorem linkA19 : Checked nodeA ⟨0,8400000000000000,0,10900000000000000⟩ := .cutX 4200000000000000 treeA2_2 linkA18
private theorem linkA20 : Checked nodeA ⟨10237500000000000,10500000000000000,0,681250000000000⟩ := .cutX 10368750000000000 treeA6_2 treeA2_1
private theorem linkA21 : Checked nodeA ⟨10237500000000000,10500000000000000,0,1362500000000000⟩ := .cutY 681250000000000 linkA20 treeA4_1
private theorem linkA22 : Checked nodeA ⟨9975000000000000,10500000000000000,0,1362500000000000⟩ := .cutX 10237500000000000 treeA7_2 linkA21
private theorem linkA23 : Checked nodeA ⟨9975000000000000,10500000000000000,0,2725000000000000⟩ := .cutY 1362500000000000 linkA22 treeA7_1
private theorem linkA24 : Checked nodeA ⟨9450000000000000,10500000000000000,0,2725000000000000⟩ := .cutX 9975000000000000 treeA4_2 linkA23
private theorem linkA25 : Checked nodeA ⟨9450000000000000,10500000000000000,0,5450000000000000⟩ := .cutY 2725000000000000 linkA24 treeA3_2
private theorem linkA26 : Checked nodeA ⟨8400000000000000,10500000000000000,0,5450000000000000⟩ := .cutX 9450000000000000 treeA8_1 linkA25
private theorem linkA27 : Checked nodeA ⟨8400000000000000,10500000000000000,0,10900000000000000⟩ := .cutY 5450000000000000 linkA26 treeA4_3
private theorem linkA28 : Checked nodeA ⟨8400000000000000,12600000000000000,0,10900000000000000⟩ := .cutX 10500000000000000 linkA27 treeA6_1
private theorem linkA29 : Checked nodeA ⟨8400000000000000,16800000000000000,0,10900000000000000⟩ := .cutX 12600000000000000 linkA28 treeA1_1
private theorem linkA30 : Checked nodeA ⟨0,16800000000000000,0,10900000000000000⟩ := .cutX 8400000000000000 linkA19 linkA29
theorem certifiedA : Checked nodeA ⟨0,16800000000000000,0,10900000000000000⟩ := linkA30
end Twelve.Ang
end

