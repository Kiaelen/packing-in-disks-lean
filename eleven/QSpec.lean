module
public import QData
@[expose] public section
namespace ElevenRoot
open Quadratic
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

noncomputable section

/-! Coordinates 0 to 20 are the eleven center pairs, omitting the height
of the seventh. The two oriented frames are given by coordinates 21 to 24.
The radius is coordinate 25. Signs of corner and edge contacts follow
the order in the eleven-square paper. -/
structure Contacts (t : Vec 26) : Prop where
  wall1 : (2*t 25)^2 - (2*(t 0) + 1)^2 - (2*(t 1) - 1)^2 = 0
  wall2 : (2*t 25)^2 - (2*(t 4) + 1)^2 - (2*(t 5) + 1)^2 = 0
  wall3 : (2*t 25)^2 - (2*(t 6) + (-(t 21) + (t 22)))^2 - (2*(t 7) + (-(t 22) - (t 21)))^2 = 0
  wall4 : (2*t 25)^2 - (2*(t 6) + (-(t 21) - (t 22)))^2 - (2*(t 7) + (-(t 22) + (t 21)))^2 = 0
  wall5 : (2*t 25)^2 - (2*(t 8) + (-(t 23) - (t 24)))^2 - (2*(t 9) + (-(t 24) + (t 23)))^2 = 0
  wall6 : (2*t 25)^2 - (2*(t 8) + ((t 23) - (t 24)))^2 - (2*(t 9) + ((t 24) + (t 23)))^2 = 0
  wall7 : (2*t 25)^2 - (2*(t 10) - 1)^2 - (2*(t 11) - 1)^2 = 0
  wall8 : (2*t 25)^2 - (2*(t 15) + 1)^2 - (2*(t 16) - 1)^2 = 0
  wall9 : (2*t 25)^2 - (2*(t 17) - 1)^2 - (2*(t 18) - 1)^2 = 0
  wall10 : (2*t 25)^2 - (2*(t 19) + (-(t 21) - (t 22)))^2 - (2*(t 20) + (-(t 22) + (t 21)))^2 = 0
  parallel1 : ((t 0) - (t 2)) - 1 = 0
  parallel2 : -((t 1) - (t 5)) - 1 = 0
  parallel3 : ((t 2) - (t 12)) - 1 = 0
  parallel4 : (-(t 24)*((t 8) - (t 13)) + (t 23)*((t 9) - (t 14))) - 1 = 0
  parallel5 : ((t 3) - (t 16)) - 1 = 0
  parallel6 : -((t 10) - (t 15)) - 1 = 0
  parallel7 : -((t 11) - (t 18)) - 1 = 0
  parallel8 : ((t 12) - (t 17)) - 1 = 0
  parallel9 : ((t 22)*((t 6) - (t 19)) - (t 21)*((t 7) - (t 20))) - 1 = 0
  tilted1 : ((t 23)*(2*((t 4) - (t 8)) - 1) + (t 24)*(2*((t 5) - (t 9)) + 1)) - 1 = 0
  tilted2 : (2*((t 14) - (t 3)) + ((t 24) - (t 23))) - 1 = 0
  tilted3 : (2*((t 7) - (t 18)) + ((t 22) - (t 21))) - 1 = 0
  tilted4 : (-(t 23)*(2*((t 19) - (t 8)) + ((t 21) - (t 22))) - (t 24)*(2*((t 20) - (t 9)) + ((t 22) + (t 21)))) - 1 = 0
  tilted5 : ((t 21)*(2*((t 13) - (t 19)) + (-(t 23) - (t 24))) + (t 22)*(2*((t 14) - (t 20)) + (-(t 24) + (t 23)))) - 1 = 0
  unitA : (t 21)^2 + (t 22)^2 - 1 = 0
  unitB : (t 23)^2 + (t 24)^2 - 1 = 0

def position (x : Vec 26) : Vec 26 := fun i => ((seed i:ℝ)+x i)/scale
def Enclosed (t : Vec 26) : Prop := ∀ i, |scale*t i-seed i| ≤ 1

theorem scale_pos : (0:ℝ) < scale := by norm_num [scale]

theorem in_box {x : Vec 26} (h : x ∈ cube 26) : Enclosed (position x) := by
  intro i
  rw [position,mul_div_cancel₀ _ scale_pos.ne',add_sub_cancel_left]
  exact coord_bound h i

theorem sum26 (a : Fin 26 → ℤ) (x : Vec 26) :
    (∑ j, (a j:ℝ)*x j) = ((a 0:ℝ)*x 0 + ((a 1:ℝ)*x 1 + ((a 2:ℝ)*x 2 + ((a 3:ℝ)*x 3 + ((a 4:ℝ)*x 4 + ((a 5:ℝ)*x 5 + ((a 6:ℝ)*x 6 + ((a 7:ℝ)*x 7 + ((a 8:ℝ)*x 8 + ((a 9:ℝ)*x 9 + ((a 10:ℝ)*x 10 + ((a 11:ℝ)*x 11 + ((a 12:ℝ)*x 12 + ((a 13:ℝ)*x 13 + ((a 14:ℝ)*x 14 + ((a 15:ℝ)*x 15 + ((a 16:ℝ)*x 16 + ((a 17:ℝ)*x 17 + ((a 18:ℝ)*x 18 + ((a 19:ℝ)*x 19 + ((a 20:ℝ)*x 20 + ((a 21:ℝ)*x 21 + ((a 22:ℝ)*x 22 + ((a 23:ℝ)*x 23 + ((a 24:ℝ)*x 24 + ((a 25:ℝ)*x 25 + 0)))))))))))))))))))))))))) := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty,Finset.sum_empty]
  rfl

end
end ElevenRoot
