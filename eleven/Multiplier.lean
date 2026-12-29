module
public import Cone

@[expose] public section
/-!
# Affine positive multipliers for quadratic inequalities

The linear weights are permitted a small residual. Away from a smaller
cube, this error is absorbed by strict diagonal dominance. All comparison
data, including outward bounds for the cubic terms, are integers.
-/
namespace Multiplier
open Finset Quadratic
set_option maxHeartbeats 2000000
variable {k n : ℕ}

structure Table (k n : ℕ) where
  a : Cone.Rows k n
  q : Fin k → List (Term n)
  p : Fin k → ℤ
  t : Cone.Rows k n
  d : Fin k → ℤ

def atIndex (i j : Fin n) : List (Term n) → ℤ
  | [] => 0
  | (a,u,v)::l => (if i=u ∧ j=v then a else 0) + atIndex i j l

def fee (i : Fin n) : List (Term n) → ℤ
  | [] => 0
  | (a,u,v)::l => (if i=u then |a| else 0) + (if i=v then |a| else 0) + fee i l

namespace Table
variable (b : Table k n)

def res (i : Fin n) := total (fun r => b.p r * b.a r i)
def mat (i j : Fin n) :=
  total fun r => b.p r * atIndex i j (b.q r) + b.t r j * b.a r i

def extra (i : Fin n) := total fun r => b.d r * fee i (b.q r)
def symm (i j : Fin n) := b.mat i j + b.mat j i
def off (i j : Fin n) := if i=j then 0 else |b.symm i j|
def diag (i : Fin n) := b.symm i i + total (b.off i) + b.extra i
def charge (e : ℤ) :=
  total (fun i => |b.res i|) + e * total (fun r => b.p r + b.d r)

def drift (r : Fin k) := total fun i => |b.t r i|
def rowOK (r : Fin k) : Bool := decide (b.d r ≤ b.p r ∧ b.drift r ≤ 32*b.d r)
def colOK (K : ℤ) (i : Fin n) : Bool := decide (b.diag i ≤ -K)
noncomputable def gap (x : Vec n) (r : Fin k) :=
  Cone.dot (b.a r) x + evalQ x (b.q r)
noncomputable def weight (x : Vec n) (r : Fin k) := (b.p r:ℝ) + Cone.dot (b.t r) x

end Table
noncomputable section

lemma eval_dense (x : Vec n) (l : List (Term n)) :
    evalQ x l = ∑ i, ∑ j, (atIndex i j l:ℝ)*x i*x j := by
  induction l with
  | nil => simp [evalQ,atIndex]
  | cons h t ih =>
    obtain ⟨a,u,v⟩ := h
    simp only [evalQ,ih,atIndex,Int.cast_add,Int.cast_ite,Int.cast_zero,add_mul,
      ite_mul,zero_mul,sum_add_distrib,ite_and,← Finset.ite_sum_zero,Fintype.sum_ite_eq']

lemma eval_cubic (x : Vec n) (l : List (Term n)) {s d : ℝ} (h : |s| ≤ d) :
    2*s*evalQ x l ≤ ∑ i, d*(fee i l:ℝ)*(x i)^2 := by
  induction l with
  | nil => simp [evalQ,fee]
  | cons u t ih =>
    obtain ⟨a,i,j⟩ := u
    simp only [evalQ,fee,Int.cast_add,Int.cast_ite,Int.cast_zero,Int.cast_abs,mul_add,
      add_mul,mul_ite,ite_mul,zero_mul,mul_zero,sum_add_distrib,Fintype.sum_ite_eq']
    have h1 := mul_le_mul_of_nonneg_right h (abs_nonneg (a:ℝ))
    rw [← abs_mul,abs_le] at h1
    have p := mul_nonneg (sub_nonneg.mpr h1.2) (sq_nonneg (x i+x j))
    have q := mul_nonneg (by linarith only [h1.1] : 0 ≤ d*|(a:ℝ)|+s*a) (sq_nonneg (x i-x j))
    linarith only [p,q,ih]

variable (b : Table k n) (x : Vec n)

theorem Table.bound_drift {r : Fin k} (ok : b.rowOK r = true)
    (hx : ∀ i, |x i| ≤ 1/32) : |Cone.dot (b.t r) x| ≤ (b.d r:ℝ) := by
  rw [rowOK,decide_eq_true_eq] at ok
  have a := (Int.cast_le (R:=ℝ)).mpr ok.2
  rw [drift,total_sum,Int.cast_sum,Int.cast_mul,Int.cast_ofNat] at a
  unfold Cone.dot
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans _ (show (∑ i, ((|b.t r i|:ℤ):ℝ)) * (1/32) ≤ (b.d r:ℝ) by linarith only [a])
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [abs_mul,Int.cast_abs]
  exact mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _)

theorem Table.sum_linear :
    ∑ r, (b.p r:ℝ) * Cone.dot (b.a r) x = ∑ i, (b.res i:ℝ)*x i := by
  simp only [Cone.dot,res,total_sum,Int.cast_sum,Int.cast_mul,sum_mul,mul_sum,mul_assoc]
  exact sum_comm

theorem Table.sum_quadratic :
    ∑ r, ((b.p r:ℝ) * evalQ x (b.q r) + Cone.dot (b.t r) x * Cone.dot (b.a r) x) =
      ∑ i, ∑ j, (b.mat i j:ℝ)*x i*x j := by
  simp only [Cone.dot,eval_dense,mat,total_sum,Int.cast_sum,Int.cast_add,Int.cast_mul,
    sum_mul,mul_sum,← sum_add_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro r _
  ring

theorem Table.sum_cubic (ok : ∀ r, b.rowOK r = true) (hx : ∀ i, |x i| ≤ 1/32) :
    2*(∑ r, Cone.dot (b.t r) x * evalQ x (b.q r)) ≤
       ∑ i, (b.extra i:ℝ)*(x i)^2 := by
  rw [mul_sum]
  simp only [extra,total_sum,Int.cast_sum,Int.cast_mul,sum_mul]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun (i : Fin n) (r : Fin k) =>
    (b.d r:ℝ)*(fee i (b.q r):ℝ)*(x i)^2)]
  apply sum_le_sum
  intro r _
  rw [← mul_assoc]
  exact eval_cubic x _ (b.bound_drift x (ok r) hx)

end
end Multiplier
