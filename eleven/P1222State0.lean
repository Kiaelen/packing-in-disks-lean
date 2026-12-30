module
public import ElevenBoard
public import X1222Tiles

@[expose] public section
set_option Elab.async false

namespace ElevenPilot.Path.C1222
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

open Twelve
noncomputable section
def initial : Domain := ⟨1,fun _ => 0x1f2c1e981e982c350586a04f2c10000000000000000000007cb07a607a60b0d4161a813cb040000⟩
def board0 : Board := starting initial
theorem seed {q t u v : Square} (h : FourCycleAll q t u v 1 2 2 2) (keys : ArgSpan args 0 argCount) : Present q t u v board0 := by
  have k := known_of (P:=initial) keys (by decide +kernel)
  have g0 := initialLabel k (by decide +kernel) h.plus.adjacent.1.left h.plus.adjacent.1.innerLeft
  have g1 := initialLabel k (by decide +kernel) h.plus.adjacent.1.right h.plus.adjacent.1.innerRight
  have g2 := initialLabel k (by decide +kernel) h.plus.adjacent.2.1.right h.plus.adjacent.2.1.innerRight
  have g3 := initialLabel k (by decide +kernel) h.plus.adjacent.2.2.1.right h.plus.adjacent.2.2.1.innerRight
  have g01 : Both q t 1 := ⟨by decide,by decide,h.plus.adjacent.1,h.tq⟩
  obtain ⟨r01,r10⟩ := blank_holds g01
  have g02 : Both q u 3 := ⟨by decide,by decide,h.plus.qu,h.plus.uq⟩
  obtain ⟨r02,r20⟩ := blank_holds g02
  have g03 : Both q v 5 := ⟨by decide,by decide,h.qv,h.plus.adjacent.2.2.2⟩
  obtain ⟨r03,r30⟩ := blank_holds g03
  have g12 : Both t u 2 := ⟨by decide,by decide,h.plus.adjacent.2.1,h.ut⟩
  obtain ⟨r12,r21⟩ := blank_holds g12
  have g13 : Both t v 4 := ⟨by decide,by decide,h.plus.tv,h.plus.vt⟩
  obtain ⟨r13,r31⟩ := blank_holds g13
  have g23 : Both u v 2 := ⟨by decide,by decide,h.plus.adjacent.2.2.1,h.vu⟩
  obtain ⟨r23,r32⟩ := blank_holds g23
  exact ⟨0,0,0,0,g0,g1,g2,g3,r01,r02,r03,r10,r12,r13,r20,r21,r23,r30,r31,r32⟩
end

end ElevenPilot.Path.C1222
