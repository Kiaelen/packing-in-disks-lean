module
public import SparseDual
@[expose] public section

/-! ## Checking a sparse three-index table by two families of slices

A list at i records the nonzero triples (row, j, coefficient) in row
order. Recovering the j-slices checks the fast evaluator. Recovering the
row slices checks the original polynomial. Matching these finite lists
avoids traversing all triples of indices.
-/
namespace Multiplier.Slice
set_option maxHeartbeats 900000
open Quadratic
variable {k n : ℕ}

abbrev Triples (k n : ℕ) := List (Fin k × Fin n × ℤ)

def fromRow (i : Fin n) : List (Term n) → Column n
  | [] => []
  | (a,u,v)::l => if i=u ∧ a≠0 then (v,a)::fromRow i l else fromRow i l

def across (r : Fin k) : Triples k n → Column n
  | [] => []
  | (s,j,v)::l => if r=s then (j,v)::across r l else across r l

def down (j : Fin n) : Triples k n → Column k
  | [] => []
  | (r,i,v)::l => if j=i then (r,v)::down j l else down j l

theorem fromRow_eq (i j : Fin n) (l : List (Term n)) :
    factor j (fromRow i l) = atIndex i j l := by
  induction l with
  | nil => rfl
  | cons e t ih =>
    rcases e with ⟨a,u,v⟩
    by_cases h : i=u
    · subst u
      by_cases g : a=0 <;> simp [fromRow,g,factor,atIndex,ih]
    · simp [fromRow,h,atIndex,ih]

theorem flip (r : Fin k) (j : Fin n) (l : Triples k n) :
    factor r (down j l) = factor j (across r l) := by
  induction l with
  | nil => rfl
  | cons e t ih =>
    rcases e with ⟨s,i,c⟩
    by_cases h : r=s <;> by_cases g : j=i <;>
      simp only [across,down,h,g,↓reduceIte,factor,zero_add] at ih ⊢ <;> rw [ih]

end Multiplier.Slice
