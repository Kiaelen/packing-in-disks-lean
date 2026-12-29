module
public import Quadratic
@[expose] public section

/-! ## A robust positive-cone certificate
For each coordinate and both signs, a nonnegative integer combination
of the inequalities approximates that signed coordinate. The checker
charges the entire absolute row error, including the geometric tolerance. -/
namespace Cone
open Quadratic Finset
set_option maxHeartbeats 1200000

abbrev Rows (k n : ℕ) := Fin k → Fin n → ℤ
variable {n k : ℕ}

def discrepancy (a : Rows k n) (b : Fin k → ℤ) (j : Fin n) (s : ℤ) : ℤ :=
  total fun i => |(if i=j then s else 0) - total (fun l => b l*a l i)|

def validRow (a : Rows k n) (b : Fin k → ℤ) (j : Fin n) (s e : ℤ) : Bool :=
  decide ((∀ l, 0 ≤ b l) ∧ discrepancy a b j s + e*total b < |s|)

noncomputable def dot (a : Fin n → ℤ) (x : Vec n) : ℝ := ∑ i, (a i:ℝ)*x i
noncomputable section

private lemma dot_bound {x : Vec n} {m : ℝ} (hm : ∀ i, |x i| ≤ m) (a : Fin n → ℤ) :
    |dot a x| ≤ (total (fun i => |a i|):ℝ)*m := by
  unfold dot
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [total_sum,Int.cast_sum,sum_mul]
  exact sum_le_sum fun i _ => by
    rw [abs_mul,Int.cast_abs]
    exact mul_le_mul_of_nonneg_left (hm i) (abs_nonneg _)

theorem bound {a : Rows k n} {b : Fin k → ℤ} {e s : ℤ} {j : Fin n} {x : Vec n} {m : ℝ}
    (hb : validRow a b j s e = true) (hp : 0 < m) (hm : ∀ i, |x i| ≤ m)
    (h : ∀ l, -(e:ℝ)*m ≤ dot (a l) x) : -|(s:ℝ)| * m < (s:ℝ)*x j := by
  simp only [validRow,decide_eq_true_eq] at hb
  have he := (Int.cast_lt (R:=ℝ)).mpr hb.2
  rw [Int.cast_add,Int.cast_mul,Int.cast_abs] at he
  have hs : -(e:ℝ)*(total b:ℝ)*m ≤ ∑ l, (b l:ℝ)*dot (a l) x := by
    rw [total_sum, Int.cast_sum, mul_sum, sum_mul]
    apply sum_le_sum
    intro i _
    exact (le_of_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left (h i) (Int.cast_nonneg (hb.1 i)))
  let r : Fin n → ℤ := fun i => (if i=j then s else 0)-total (fun l => b l*a l i)
  have hd : dot r x = (s:ℝ)*x j - ∑ l, (b l:ℝ)*dot (a l) x := by
    simp only [dot,r,total_sum,Int.cast_sub,Int.cast_ite,Int.cast_zero,Int.cast_sum,Int.cast_mul,
      sub_mul,sum_sub_distrib,ite_mul,zero_mul,Fintype.sum_ite_eq']
    congr 1
    simp only [sum_mul,mul_sum,mul_assoc]
    exact sum_comm
  have hr : |dot r x| ≤ (discrepancy a b j s:ℝ)*m := dot_bound hm r
  rw [hd] at hr
  linarith only [hs, (abs_le.mp hr).1,mul_lt_mul_of_pos_right he hp]

theorem collapse {a : Rows k n} {e s : ℤ} {x : Vec n} (hs : 0 < s)
    (hc : ∀ j : Fin n, ∃ b c, validRow a b j s e = true ∧ validRow a c j (-s) e = true)
    (h : ∀ l, -(e:ℝ)*dist x 0 ≤ dot (a l) x) : x = 0 := by
  by_contra hn
  have hp := dist_pos.mpr hn
  have hsp : (0:ℝ) < s := by exact_mod_cast hs
  have hm (i : Fin n) : |x i| ≤ dist x 0 := by simpa using delta_bound x 0 i
  apply lt_irrefl (dist x 0)
  apply (dist_pi_lt_iff hp).mpr
  intro j
  obtain ⟨b,c,hb,hd⟩ := hc j
  have hl := bound hb hp hm h
  have hu := bound hd hp hm h
  rw [abs_of_pos hsp] at hl
  rw [Int.cast_neg,abs_neg,abs_of_pos hsp] at hu
  rw [Real.dist_eq,Pi.zero_apply,sub_zero,abs_lt]
  constructor <;> apply lt_of_mul_lt_mul_left _ hsp.le <;> linarith only [hl,hu]

end
end Cone
