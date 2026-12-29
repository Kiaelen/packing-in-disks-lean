module
public import Y1123Support
public import P1123Step1
public import P1123Step2
public import P1123Step3
public import P1123Step4
public import P1123Step5
public import P1123Step6
public import P1123Step7
public import P1123Step8
public import P1123Step9
public import P1123Step10
public import P1123Step11
public import P1123Step12
public import P1123Step13
public import P1123Step14
public import P1123Step15
public import P1123Step16
public import P1123Step17
public import P1123Step18
public import P1123Step19
public import P1123Step20

@[expose] public section

namespace ElevenPilot.Path.C1123
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

open Twelve
noncomputable section
theorem impossible {q t u v : Square} (h : FourCycleAll q t u v 1 1 2 3) : False := by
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
  have s12 := stage12 h compact s11
  have s13 := stage13 h compact s12
  have s14 := stage14 h compact s13
  have s15 := stage15 h compact s14
  have s16 := stage16 h compact s15
  have s17 := stage17 h compact s16
  have s18 := stage18 h compact s17
  have s19 := stage19 h compact s18
  exact stage20 h compact s19
end

end ElevenPilot.Path.C1123
