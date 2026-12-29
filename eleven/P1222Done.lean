module
public import Y1222Support
public import P1222Step1
public import P1222Step2
public import P1222Step3
public import P1222Step4
public import P1222Step5
public import P1222Step6
public import P1222Step7
public import P1222Step8
public import P1222Step9
public import P1222Step10
public import P1222Step11
public import P1222Step12

@[expose] public section

namespace ElevenPilot.Path.C1222
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

open Twelve
noncomputable section
theorem impossible {q t u v : Square} (h : FourCycleAll q t u v 1 2 2 2) : False := by
  have s0 := seed h compact
  have s1 := stage1 h compact s0
  have s2 := stage2 h compact s1
  have s3 := stage3 h compact s2
  have s4 := stage4 h compact s3
  have s5 := stage5 h compact s4
  have s6 := stage6 h compact s5
  have s7 := stage7 h compact s6
  have s8 := stage8 h compact s7
  have s9 := stage9 h compact s8
  have s10 := stage10 h compact s9
  have s11 := stage11 h compact s10
  exact stage12 h compact s11
end

end ElevenPilot.Path.C1222
