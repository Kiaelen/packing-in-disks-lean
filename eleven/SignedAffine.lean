module
public import Dominance

@[expose] public section
/-!
# Enclosing perturbations by signed affine multipliers

For each coordinate we use two affine functions of the perturbation vector.
The coefficient of each gap is nonnegative throughout the cube. Its maximum
also controls the cost of the change of radius in the wall inequalities.
A certificate must pay the error in its linear row and every one of these
costs. The quadratic and cubic terms together have nonpositive sum.
-/
namespace Multiplier.Table
open Finset Quadratic
set_option maxHeartbeats 2400000
variable {k n : ℕ} (b : Table k n) (e : Fin k → ℤ)

def bill := total fun r => (b.p r + b.d r) * e r

def directed (j : Fin n) (s : ℤ) : Bool :=
  decide ((∀ r, b.rowOK r = true) ∧ (∀ i, b.diag i ≤ 0) ∧
    Cone.discrepancy b.a b.p j s + b.bill e < |s|)

noncomputable section

theorem lower_bound (x : Vec n) (ok : ∀ r, b.rowOK r = true) (hx : ∀ i, |x i| ≤ 1/32)
    (he : ∀ r, 0 ≤ e r) (hp : ∀ r, -(e r:ℝ)*dist x 0 ≤ b.gap x r) :
    -(b.bill e:ℝ)*dist x 0 ≤ ∑ r, b.weight x r * b.gap x r := by
  rw [bill,total_sum,Int.cast_sum,← sum_neg_distrib,sum_mul]
  apply sum_le_sum
  intro r _
  have hd := abs_le.mp (b.bound_drift x (ok r) hx)
  have a := ok r
  rw [rowOK,decide_eq_true_eq] at a
  have h1 := (Int.cast_le (R:=ℝ)).mpr a.1
  have h2 : 0 ≤ b.weight x r := by unfold weight; linarith only [hd,h1]
  have h3 : b.weight x r ≤ ((b.p r+b.d r:ℤ):ℝ) := by
    rw [Int.cast_add,weight]; linarith only [hd]
  have h4 := mul_le_mul_of_nonpos_right h3
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Int.cast_nonneg (R:=ℝ) (he r)))
      (dist_nonneg : 0 ≤ dist x 0))
  rw [Int.cast_mul]
  linarith only [h4,mul_le_mul_of_nonneg_left (hp r) h2]

theorem upper_bound (x : Vec n) (ok : ∀ r, b.rowOK r = true) (hx : ∀ i, |x i| ≤ 1/32)
    (hc : ∀ i, b.diag i ≤ 0) :
    (∑ r, b.weight x r * b.gap x r) ≤ ∑ i, (b.res i:ℝ)*x i := by
  have eq : (∑ r, b.weight x r*b.gap x r) =
      (∑ r, (b.p r:ℝ)*Cone.dot (b.a r) x) +
      (∑ r, ((b.p r:ℝ)*evalQ x (b.q r)+Cone.dot (b.t r) x*Cone.dot (b.a r) x))+
      (∑ r, Cone.dot (b.t r) x*evalQ x (b.q r)) := by
    simp only [← sum_add_distrib]
    apply sum_congr rfl
    intro r _
    unfold weight gap
    ring
  have h : (∑ i, (b.diag i:ℝ)*(x i)^2) ≤ 0 := by
    apply sum_nonpos
    intro i _
    exact mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr (hc i)) (sq_nonneg _)
  rw [eq,b.sum_linear,b.sum_quadratic]
  linarith only [h,b.sum_cubic x ok hx,b.dominance x]

theorem signed_bound {j : Fin n} {s : ℤ} (x : Vec n)
    (ok : b.directed e j s = true) (hx : ∀ i, |x i| ≤ 1/32)
    (he : ∀ r, 0 ≤ e r) (hp : ∀ r, -(e r:ℝ)*dist x 0 ≤ b.gap x r)
    (hm : 0 < dist x 0) : -|(s:ℝ)| * dist x 0 < (s:ℝ)*x j := by
  rw [directed,decide_eq_true_eq] at ok
  have ht := (Int.cast_lt (R:=ℝ)).mpr ok.2.2
  rw [Int.cast_add,Int.cast_abs] at ht
  let a (i : Fin n) : ℤ := (if i=j then s else 0)-b.res i
  have h : |Cone.dot a x| ≤ (Cone.discrepancy b.a b.p j s:ℝ)*dist x 0 := by
    change |∑ i, (a i:ℝ)*x i| ≤ (total (fun i => |a i|):ℝ)*dist x 0
    rw [total_sum,Int.cast_sum,sum_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    have hi : |x i| ≤ dist x 0 := by simpa using delta_bound x 0 i
    rw [abs_mul,Int.cast_abs]
    exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)
  have eq : Cone.dot a x = (s:ℝ)*x j - ∑ i, (b.res i:ℝ)*x i := by
    simp only [Cone.dot,a,Int.cast_sub,Int.cast_ite,Int.cast_zero,sub_mul,sum_sub_distrib,
      ite_mul,zero_mul,Fintype.sum_ite_eq']
  rw [eq] at h
  linarith only [(abs_le.mp h).1,mul_lt_mul_of_pos_right ht hm,
    b.lower_bound e x ok.1 hx he hp,b.upper_bound x ok.1 hx ok.2.1]

end
end Multiplier.Table
