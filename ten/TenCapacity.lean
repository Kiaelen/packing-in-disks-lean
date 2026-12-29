module

public import TenMeasure
public import TenArc

@[expose] public section
/-!
# Sharp capacity using one angular budget and eleven weighted circles

The capacity conclusion does not use the exclusion of three narrow squares.
-/
namespace Twelve.TenMeasure
open TenArc Real Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000

variable {n : ℕ} {Q : Fin n → Square}

def wideSet (Q : Fin n → Square) := univ.filter fun i => ¬Narrow (Q i)

theorem mem_wideSet (i : Fin n) :
    i ∈ wideSet Q ↔ 1 ≤ (Q i).a^2+(Q i).b^2 ∨
      80657/100000 ≤ max |(Q i).a| |(Q i).b| := by
  rw [wideSet, mem_filter, and_iff_right (mem_univ i)]
  simp only [Narrow, Inner, ← not_lt]
  tauto

theorem narrow_wide (Q : Fin n → Square) :
    (narrowSet Q).card + (wideSet Q).card = n := by
  unfold narrowSet wideSet
  have h := card_filter_add_card_filter_not (s := univ) (fun i => Narrow (Q i))
  rw [card_univ, Fintype.card_fin] at h
  convert h using 1


theorem angular_nonneg (q : Square) {ρ : ℝ} (hr : 0 < ρ) : 0 ≤ angular q ρ := by
  rw [quarters, sector_value hr, sector_value hr, sector_value hr, sector_value hr]
  exact add_nonneg (le_max_right _ _) (add_nonneg (le_max_right _ _)
    (add_nonneg (le_max_right _ _) (le_max_right _ _)))

theorem subset_cap (Q : Fin n → Square) {s : ℝ} (p : Packing Q s)
    (u : Finset (Fin n)) {ρ : ℝ} (hr : 0 < ρ) :
    ∑ i ∈ u, angular (Q i) ρ ≤ 2*π :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ u)
    (fun _ _ _ => angular_nonneg _ hr)).trans (angular_cap p _)

theorem wide_payment (p : Packing Q (9/2)) (i : Fin n) (h : i ∈ wideSet Q) :
    π/4 ≤ angular (Q i) r ∧ (angular (Q i) r = π/4 →
      Extremal (max |(Q i).a| |(Q i).b|) (min |(Q i).a| |(Q i).b|)) :=
  arc _ ((containment _ _).mp (p.1 i)) ((mem_wideSet i).mp h)

theorem wide_card (p : Packing Q (9/2)) : (wideSet Q).card ≤ 8 := by
  have h := (sum_le_sum (s := wideSet Q) (fun i hi => (wide_payment p i hi).1)).trans
    (subset_cap Q p _ r_pos)
  rw [sum_const, nsmul_eq_mul] at h
  have hc : ((wideSet Q).card : ℝ) * π ≤ 8*π := by linarith
  exact_mod_cast (mul_le_mul_iff_left₀ pi_pos).mp hc

theorem wide_extremal (p : Packing Q (9/2)) (h : (wideSet Q).card = 8)
    (i : Fin n) (hi : i ∈ wideSet Q) :
    Extremal (max |(Q i).a| |(Q i).b|) (min |(Q i).a| |(Q i).b|) := by
  apply (wide_payment p i hi).2
  apply le_antisymm _ (wide_payment p i hi).1
  by_contra! hlt
  have hsum := sum_lt_sum (fun j hj => (wide_payment p j hj).1) ⟨i,hi,hlt⟩
  have hbad := hsum.trans_le (subset_cap Q p _ r_pos)
  rw [sum_const, h, nsmul_eq_mul] at hbad
  norm_num at hbad
  linarith

/-- At the target squared radius, at most ten unit squares fit. -/
theorem capacity (p : Packing Q (9/2)) : n ≤ 10 := by
  have hw := wide_card p
  have hn := narrow_wide Q
  have hc := count_bound p
  have he : (narrowSet Q).card ≤ (innerSet Q).card := by
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩
  omega

def tenExample (i : Fin 10) : Square :=
  let c := Ten.centers 1 1 (-3/2) (-1/2) (1/2) (3/2) i
  ⟨c.1,c.2,0⟩

theorem ten_attained : Packing tenExample (9/2) := by
  have hl := Ten.facts.1
  have h := Ten.family 1 1 (-3/2) (-1/2) (1/2) (3/2)
    (by norm_num) (by linarith) (by norm_num) (by linarith)
    (by linarith) (by norm_num) (by norm_num) (by norm_num) hl
  constructor
  · intro i z hz
    rw [← Ten.facts.2.2.2]
    apply h.2.1 i z
    simpa [Square.closed, frame, tenExample, Ten.closed, Ten.frame] using hz
  · intro i j hij z hi hj
    apply h.2.2 i j hij z
    · simpa [Square.inside, frame, tenExample, Ten.inside, Ten.frame] using hi
    · simpa [Square.inside, frame, tenExample, Ten.inside, Ten.frame] using hj

theorem exact_capacity : IsGreatest {n : ℕ | ∃ Q : Fin n → Square, Packing Q (9/2)} 10 :=
  ⟨⟨_,ten_attained⟩,fun _ ⟨_,h⟩ => capacity h⟩

theorem ten_cases {Q : Fin 10 → Square} (p : Packing Q (9/2)) :
    ((narrowSet Q).card = 2 ∧ (wideSet Q).card = 8) ∨
    ((narrowSet Q).card = 3 ∧ (wideSet Q).card = 7 ∧ innerSet Q = narrowSet Q) := by
  have hw := wide_card p
  have hn := narrow_wide Q
  by_cases h : 3 ≤ (narrowSet Q).card
  · obtain ⟨hc,eq⟩ := three_force_exactly_three p h
    rw [eq] at hc
    exact Or.inr ⟨hc,by omega,eq⟩
  · exact Or.inl ⟨by omega,by omega⟩

end
end Twelve.TenMeasure
