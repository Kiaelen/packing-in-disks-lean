module
public import QData
@[expose] public section
namespace ElevenRoot
open Quadratic
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

noncomputable section

def position (x : Vec 26) : Vec 26 := fun i => ((seed i:ℝ)+x i)/scale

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
