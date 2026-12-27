module

public import TwelvePort.CasesE000
public import TwelvePort.CasesE001
public import TwelvePort.CasesE002
public import TwelvePort.CasesE003
public import TwelvePort.CasesE004
public import TwelvePort.CasesE005
public import TwelvePort.CasesE006
public import TwelvePort.CasesE007

@[expose] public section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

-- ProofE.lean
section
namespace Twelve.Ang
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

private theorem linkE14 : CheckedE 0 4787856899530900 := .cut 3702286483662911 treeE6_1 treeE3_1
private theorem linkE15 : CheckedE 4787856899530900 5311957830350097 := .cut 5060298490505081 treeE7_1 treeE2_1
private theorem linkE16 : CheckedE 0 5311957830350097 := .cut 4787856899530900 linkE14 linkE15
private theorem linkE17 : CheckedE 5311957830350097 7391723212734729 := .cut 6051045210089136 treeE5_1 treeE1_1
private theorem linkE18 : CheckedE 7391723212734729 10900000000000000 := .cut 8198799550894344 treeE4_1 treeE0_1
private theorem linkE19 : CheckedE 5311957830350097 10900000000000000 := .cut 7391723212734729 linkE17 linkE18
private theorem linkE20 : CheckedE 0 10900000000000000 := .cut 5311957830350097 linkE16 linkE19
theorem certifiedE : CheckedE 0 10900000000000000 := linkE20
end Twelve.Ang
end

