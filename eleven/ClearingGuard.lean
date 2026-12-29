module
public import ClearingBarrier
public import ClearingInner
@[expose] public section

/-! ## Starting box after the universal three-neighbor tests -/
namespace ElevenPilot.Clearing
open Real Twelve Short
noncomputable section
set_option maxHeartbeats 2500000

def guarded : Domain := fun i =>
  if i=0 then {foundation 0 with Y:= -360000}
  else if i=7 then Ring.goal.clip else foundation i

theorem Outside.barrier {F : Sites} (h : Outside F) : 36/100 < -(F 0).b := by
  have p := Ring.impossible h Ring.barrier
  norm_num [localY] at p
  linarith only [p]

theorem Outside.guarded {F : Sites} (h : Outside F) : Located guarded F := by
  intro i
  unfold ElevenPilot.Clearing.guarded
  split
  · subst i
    have p := h.location 0
    exact ⟨p.x,p.y,p.t,p.X,by
      change localY (F 0) ≤ ((-360000:ℤ):ℝ)
      norm_num [localY]
      linarith only [h.barrier],p.T⟩
  split
  · subst i
    exact (Ring.common h Ring.inner).1
  exact h.location i

theorem Outside.band {F : Sites} (h : Outside F) :
    -7/10 ≤ (F 7).b+((F 7).θ-origin F) ∧ (F 7).b+((F 7).θ-origin F) ≤ 31/100 := by
  have p := (Ring.common h Ring.inner).2
  norm_num [Ring.goal,localY,rot] at p
  constructor <;> linarith only [p.1,p.2]

end
end ElevenPilot.Clearing
