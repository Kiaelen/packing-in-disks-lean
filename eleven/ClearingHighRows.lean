module
public import ClearingRimRates
@[expose] public section

/-! ## Integral rows for the two one-sided outer bounds -/
namespace ElevenPilot.Clearing
open Real Twelve Short
noncomputable section
set_option maxHeartbeats 1800000

def rate14Enough (B : Domain) : Bool := decide ((B 6).X ≤ 1435000)
def rate16Enough (B : Domain) : Bool := decide ((B 6).X ≤ 1480000)
def rate14Row : Row :=
  .pair 0 6 ⟨140000000,0,100000000⟩ ⟨140000000,0,-100000000⟩ 34159266000000
def rate16Row : Row :=
  .pair 0 6 ⟨160000000,0,100000000⟩ ⟨160000000,0,-100000000⟩ (-5840734000000)

variable {F : Sites} {B : Domain}

theorem rate14_holds (h : (F 6).a ≤ 1435/1000 → Low F (14/10))
    (p : Located B F) (e : rate14Enough B=true) : rate14Row.Holds F := by
  have c := (p 6).X.trans (Int.cast_le (R:=ℝ) |>.mpr (of_decide_eq_true e))
  norm_num [localX] at c
  have u := h (by linarith only [c])
  unfold Low at u
  simp only [rate14Row,Row.Holds,Row.pair_value,Weight.value,localX,rot]
  push_cast
  linarith only [u,pi_lt_d20]

theorem rate16_holds (h : (F 6).a ≤ 148/100 → Low F (16/10))
    (p : Located B F) (e : rate16Enough B=true) : rate16Row.Holds F := by
  have c := (p 6).X.trans (Int.cast_le (R:=ℝ) |>.mpr (of_decide_eq_true e))
  norm_num [localX] at c
  have u := h (by linarith only [c])
  unfold Low at u
  simp only [rate16Row,Row.Holds,Row.pair_value,Weight.value,localX,rot]
  push_cast
  linarith only [u,pi_lt_d20]

end
end ElevenPilot.Clearing
