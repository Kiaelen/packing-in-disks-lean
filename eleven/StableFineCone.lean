module
public import StableFineData

@[expose] public section
/-! ## A positive-cone estimate with a separate budget per inequality -/
namespace LocalEleven.Fine
open Quadratic Finset Cone
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {n k : ℕ} {x : Vec n} {m : ℝ}

private theorem residual (hm : ∀ i, |x i| ≤ m) (a : Fin n → ℤ) :
    |dot a x| ≤ (total (fun i => |a i|):ℝ)*m := by
  unfold dot
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [total_sum,Int.cast_sum,sum_mul]
  exact sum_le_sum fun i _ => by
    rw [abs_mul,Int.cast_abs]
    exact mul_le_mul_of_nonneg_left (hm i) (abs_nonneg _)

def budget (a : Rows k n) (e b : Fin k → ℤ) (j : Fin n) (s : ℤ) : Prop :=
  (∀ i, 0 ≤ b i) ∧ discrepancy a b j s + total (fun i => b i * e i) < |s|

private theorem signed {a : Rows k n} {e b : Fin k → ℤ} {j : Fin n} {s : ℤ}
    (hb : budget a e b j s) (hp : 0 < m) (hm : ∀ i, |x i| ≤ m)
    (h : ∀ i, -(e i:ℝ)*m ≤ dot (a i) x) : -|(s:ℝ)| * m < (s:ℝ)*x j := by
  have he := (Int.cast_lt (R:=ℝ)).mpr hb.2
  rw [Int.cast_add,Int.cast_abs] at he
  have hs : -(total (fun i => b i * e i):ℝ)*m ≤ ∑ i, (b i:ℝ)*dot (a i) x := by
    rw [total_sum,Int.cast_sum,← sum_neg_distrib,sum_mul]
    apply sum_le_sum
    intro i _
    rw [Int.cast_mul]
    exact (le_of_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left (h i) (Int.cast_nonneg (hb.1 i)))
  let v : Fin n → ℤ := fun i => (if i=j then s else 0)-total (fun l => b l*a l i)
  have hd : dot v x = (s:ℝ)*x j - ∑ l, (b l:ℝ)*dot (a l) x := by
    simp only [dot,v,total_sum,Int.cast_sub,Int.cast_ite,Int.cast_zero,Int.cast_sum,Int.cast_mul,
      sub_mul,sum_sub_distrib,ite_mul,zero_mul,Fintype.sum_ite_eq']
    congr 1
    simp only [sum_mul,mul_sum,mul_assoc]
    exact sum_comm
  have hr : |dot v x| ≤ (discrepancy a b j s:ℝ)*m := residual hm v
  rw [hd] at hr
  linarith only [hs,(abs_le.mp hr).1,mul_lt_mul_of_pos_right he hp]

private theorem squeeze {a : Rows k n} {e : Fin k → ℤ} {s : ℤ}
    (hs : 0 < s) (hc : ∀ j, ∃ b c, budget a e b j s ∧ budget a e c j (-s))
    (hp : 0 < dist x 0) (h : ∀ i, -(e i:ℝ)*dist x 0 ≤ dot (a i) x) : False := by
  have hF : (0:ℝ) < s := by exact_mod_cast hs
  have hm (i : Fin n) : |x i| ≤ dist x 0 := by simpa using delta_bound x 0 i
  apply lt_irrefl (dist x 0)
  apply (dist_pi_lt_iff hp).mpr
  intro j
  obtain ⟨b,c,hb,hc'⟩ := hc j
  have hl := signed hb hp hm h
  have hu := signed hc' hp hm h
  rw [abs_of_pos hF] at hl
  rw [Int.cast_neg,abs_neg,abs_of_pos hF] at hu
  rw [Real.dist_eq,Pi.zero_apply,sub_zero,abs_lt]
  constructor <;> apply lt_of_mul_lt_mul_left _ hF.le <;> linarith only [hl,hu]

/-- If every row pays at most its own fee, the norm must vanish. -/
theorem collapse {x : Vec 31} (hp : 0 < dist x 0)
    (h : ∀ i, -(charge i:ℝ)*dist x 0 ≤ dot (A i) x) : False := by
  refine squeeze (by decide +kernel : 0 < F) ?_ hp h
  intro j
  obtain ⟨b,c,hb,hc⟩ := dual j
  refine ⟨b,c,?_,?_⟩
  · unfold valid at hb
    have hb' := of_decide_eq_true hb
    unfold budget
    rw [← checkError_eq]
    exact hb'
  · unfold valid at hc
    have hc' := of_decide_eq_true hc
    unfold budget
    rw [← checkError_eq]
    exact hc'

end
end LocalEleven.Fine
