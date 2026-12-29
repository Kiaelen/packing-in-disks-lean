module

public import TenNode

@[expose] public section

/-!
# Eight disjoint open arcs of width π/4 have exact spacing

Fix one of the arcs. The seven other midpoints lie in a closed interval
of length six eighths of a turn. Distinct midpoints occupy different
half-open bins of width one eighth. The seventh bin consists of a single
endpoint. This gives a successor without choosing a cyclic ordering.
-/
namespace Twelve.TenArc
open Real Ten Rigid
noncomputable section

variable {n : ℕ} {Q : Fin n → Square} {s : ℝ}

theorem separation (p : Packing Q s) {i j : Fin n} (hne : i ≠ j)
    {α β : ℝ} (hi : Node (turn α (Q i))) (hj : Node (turn β (Q j)))
    (hle : α ≤ β) : α + π/4 ≤ β := by
  by_contra! h
  let t := (α+β)/2
  apply p.2 i j hne (ray r t)
  · rw [← turn_ray α]
    exact hi.inside_ray (by unfold t; linarith) (by unfold t; linarith)
  · rw [← turn_ray β]
    exact hj.inside_ray (by unfold t; linarith) (by unfold t; linarith)

theorem next_node (p : Packing Q s) (U : Finset (Fin n)) (hcard : U.card = 8)
    (he : ∀ i ∈ U, Extremal (max |(Q i).a| |(Q i).b|) (min |(Q i).a| |(Q i).b|))
    {i : Fin n} (hi : i ∈ U) {α : ℝ} (hα : Node (turn α (Q i))) :
    ∃ j ∈ U, j ≠ i ∧ Node (turn (α+π/4) (Q j)) := by
  let V := U.erase i
  have hm {j : Fin n} (h : j ∈ V) : j ≠ i ∧ j ∈ U := Finset.mem_erase.mp h
  have hδ : 0 < π/4 := by linarith [pi_pos]
  have hrep (j : Fin n) :
      ∃ β : ℝ, j ∈ V → (α+π/4 ≤ β ∧ β ≤ α+7*π/4) ∧ Node (turn β (Q j)) := by
    by_cases hj : j ∈ V
    · obtain ⟨hne,hj'⟩ := hm hj
      obtain ⟨γ,hγ⟩ := node_exists _ (he j hj')
      obtain ⟨k,⟨hk,hk'⟩,_⟩ :=
        existsUnique_sub_zsmul_mem_Ico (show 0 < 2*π by positivity) γ α
      have hβ : Node (turn (γ-k • (2*π)) (Q j)) :=
        ((node_periodic (Q j)).sub_zsmul_eq (x := γ) k).symm ▸ hγ
      have hα' : Node (turn (α+2*π) (Q i)) := Eq.mpr (node_periodic (Q i) α) hα
      have hu := separation p hne hβ hα' hk'.le
      exact ⟨_,fun _ => ⟨⟨separation p hne.symm hα hβ hk,by linarith⟩,hβ⟩⟩
    · exact ⟨0,fun h => (hj h).elim⟩
  choose t ht using hrep
  let scaled := fun j => (α+7*π/4 - t j) / (π/4)
  let bin := fun j => ⌊scaled j⌋₊
  have hsc {j : Fin n} (hj : j ∈ V) : 0 ≤ scaled j ∧ scaled j ≤ 6 := by
    obtain ⟨⟨hlo,hhi⟩,_⟩ := ht j hj
    exact ⟨div_nonneg (by linarith) hδ.le, (div_le_iff₀ hδ).mpr (by linarith)⟩
  have hmap : Set.MapsTo bin (↑V) (↑(Finset.range 7)) := by
    intro j hj
    apply Finset.mem_range.mpr
    unfold bin
    rw [Nat.floor_lt (hsc hj).1]
    norm_num
    linarith [(hsc hj).2]
  have hs {j k : Fin n} (hj : j ∈ V) (hk : k ∈ V) (hne : j ≠ k)
      (h : t j ≤ t k) : bin k ≠ bin j := by
    have hg := separation p hne (ht j hj).2 (ht k hk).2 h
    have hstep : scaled k + 1 ≤ scaled j := by
      unfold scaled
      rw [div_add_one hδ.ne',div_le_div_iff_of_pos_right hδ]
      linarith
    intro eq
    have h1 : (bin k : ℝ) ≤ scaled k := Nat.floor_le (hsc hk).1
    have h2 : scaled j < (bin j : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [eq] at h1
    linarith
  have hinj : Set.InjOn bin (↑V) := by
    intro j hj k hk eq
    by_contra hne
    rcases le_total (t j) (t k) with h|h
    · exact hs hj hk hne h eq.symm
    · exact hs hk hj (Ne.symm hne) h eq
  have hc : (Finset.range 7).card ≤ V.card := by
    rw [Finset.card_range, show V = U.erase i from rfl, Finset.card_erase_of_mem hi,hcard]
  have hsurj := Finset.surjOn_of_injOn_of_card_le bin hmap hinj hc
  obtain ⟨j,hj,hj6⟩ := hsurj (show 6 ∈ (↑(Finset.range 7) : Set ℕ) from
    Finset.mem_range.mpr (by decide))
  have hlow : (bin j : ℝ) ≤ scaled j := Nat.floor_le (hsc hj).1
  rw [hj6] at hlow
  norm_num [scaled] at hlow
  have heq : t j = α+π/4 := by
    have h := (le_div_iff₀ hδ).mp hlow
    linarith [(ht j hj).1.1]
  exact ⟨j,(hm hj).2,(hm hj).1,heq ▸ (ht j hj).2⟩

end
end Twelve.TenArc
