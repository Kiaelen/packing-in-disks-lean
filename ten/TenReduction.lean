module

public import TenCapacity
public import TenArcStrict

@[expose] public section
namespace Twelve.TenMeasure
open TenArc Real Finset
noncomputable section

/-- At eight saturated arcs there must be a corner. Compare a slightly
smaller circle. Every noncorner equality arc would strictly widen. -/
theorem corner_exists {n : ℕ} {Q : Fin n → Square} (p : Packing Q (9/2))
    (h : (wideSet Q).card = 8) : ∃ i ∈ wideSet Q, |(Q i).a| = 1 ∧ |(Q i).b| = 1 := by
  by_contra hh
  have big : ∀ i ∈ wideSet Q, π/4 < angular (Q i) (129/100) := by
    intro i hi
    exact strict_noncorner _ (wide_extremal p h i hi) (fun hc => hh ⟨i,hi,hc⟩)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (wideSet Q).card by omega)
  have e := (sum_lt_sum (fun i hi => (big i hi).le) ⟨j,hj,big j hj⟩).trans_le
    (subset_cap Q p _ (show (0:ℝ) < 129/100 by norm_num))
  rw [sum_const,h,nsmul_eq_mul] at e
  norm_num at e
  linarith

/-- The only possible obstruction to the lower bound has exactly three
narrow squares and no other inner squares. -/
theorem strict_reduction {Q : Fin 10 → Square} {s : ℝ} (p : Packing Q s)
    (hs : s < 9/2) :
    (narrowSet Q).card = 3 ∧ (wideSet Q).card = 7 ∧ innerSet Q = narrowSet Q := by
  have pt : Packing Q (9/2) := ⟨fun i z hz => (p.1 i z hz).trans hs.le,p.2⟩
  rcases ten_cases pt with ⟨_,h⟩|h
  · obtain ⟨i,_,a,b⟩ := corner_exists pt h
    have e := ((containment _ _).mp (p.1 i)).trans_lt hs
    norm_num [Square.far,a,b] at e
  · exact h

def ThreeExcluded : Prop :=
  ∀ Q : Fin 10 → Square, Packing Q (9/2) →
    (narrowSet Q).card = 3 → innerSet Q = narrowSet Q → False

theorem lower_of_three (h : ThreeExcluded) {Q : Fin 10 → Square} {s : ℝ}
    (p : Packing Q s) : 9/2 ≤ s := by
  by_contra! hs
  obtain ⟨a,_,b⟩ := strict_reduction p hs
  exact h Q ⟨fun i z hz => (p.1 i z hz).trans hs.le,p.2⟩ a b

end
end Twelve.TenMeasure
