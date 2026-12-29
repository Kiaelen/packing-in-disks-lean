module
public import SignedAffine
@[expose] public section

/-! ## Sparse transpose for the integer checker

The original lists of quadratic terms are ordered, with possible duplicates.
A sparse column acts on a weight vector by a list fold. To amortize the
cost across different certificates we check the three transposes once.
-/
namespace Multiplier
open Finset Quadratic
set_option maxHeartbeats 2000000
variable {k n : ℕ}
abbrev Column (k : ℕ) := List (Fin k × ℤ)

def factor (r : Fin k) : Column k → ℤ
  | [] => 0
  | (s,x)::l => (if r=s then x else 0) + factor r l

def applyCol (p : Fin k → ℤ) : Column k → ℤ
  | [] => 0
  | (s,x)::l => p s*x + applyCol p l

lemma applyCol_eq (p : Fin k → ℤ) (l : Column k) :
    applyCol p l = ∑ r, p r * factor r l := by
  induction l with
  | nil => simp [applyCol,factor]
  | cons h t ih =>
    rcases h with ⟨s,x⟩
    simp only [applyCol,ih,factor,mul_add,sum_add_distrib,mul_ite,mul_zero,Fintype.sum_ite_eq']

structure Sparse (k n : ℕ) where
  a : Fin n → Column k
  q : Fin n → Fin n → Column k
  f : Fin n → Column k

namespace Sparse
variable (D : Sparse k n) (b : Table k n)

structure Reflects : Prop where
  equalA : ∀ i r, factor r (D.a i) = b.a r i
  equalQ : ∀ i j r, factor r (D.q i j) = atIndex i j (b.q r)
  equalF : ∀ i r, factor r (D.f i) = fee i (b.q r)

def entry (i j : Fin n) :=
  applyCol b.p (D.q i j) + applyCol (fun r => b.t r j) (D.a i)

def diag (i : Fin n) :=
  2 * D.entry b i i +
  total (fun j => if i=j then 0 else |D.entry b i j + D.entry b j i|) +
  applyCol b.d (D.f i)

def delta (j : Fin n) (s : ℤ) :=
  total (fun i => |(if i=j then s else 0) - applyCol b.p (D.a i)|)

def check (e : Fin k → ℤ) (j : Fin n) (s : ℤ) : Bool :=
  decide ((∀ r, b.rowOK r = true) ∧ (∀ i, D.diag b i ≤ 0) ∧ D.delta b j s + b.bill e < |s|)

theorem entry_eq (h : D.Reflects b) (i j : Fin n) : D.entry b i j = b.mat i j := by
  simp only [entry,applyCol_eq,h.equalA,h.equalQ,Table.mat,total_sum,sum_add_distrib]

theorem diag_eq (h : D.Reflects b) (i : Fin n) : D.diag b i = b.diag i := by
  simp only [diag,D.entry_eq b h,applyCol_eq,h.equalF,Table.diag,Table.off,
    Table.symm,Table.extra,total_sum,two_mul]

theorem delta_eq (h : D.Reflects b) (j : Fin n) (s : ℤ) :
    D.delta b j s = Cone.discrepancy b.a b.p j s := by
  simp only [delta,applyCol_eq,h.equalA,Cone.discrepancy,total_sum]

theorem reflect (h : D.Reflects b) {e : Fin k → ℤ} {j : Fin n} {s : ℤ}
    (ok : D.check b e j s = true) : b.directed e j s = true := by
  rw [check,decide_eq_true_eq] at ok
  rw [Table.directed,decide_eq_true_eq]
  simp only [D.diag_eq b h,D.delta_eq b h] at ok
  exact ok

end Sparse
end Multiplier
