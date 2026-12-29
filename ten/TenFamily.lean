module

public import Row
public import TenReduction

@[expose] public section
/-! ## The full continuous family up to rotation and relabelling -/
namespace Twelve.TenClass
open Real Rigid TenMeasure TenArc Finset
noncomputable section

theorem Parameters.feasible (p : Parameters) :
    Ten.Packing p.sites (fun _ => 0) Ten.Rstar :=
  Ten.family _ _ _ _ _ _ p.ha p.ha' p.hb p.hb' p.ht p.htu p.huv p.hvw p.hw

theorem Parameters.distinct (p : Parameters) : Function.Injective p.sites := by
  intro i j he
  by_contra hn
  apply p.feasible.2.2 i j hn (p.sites i)
  · simp [Ten.inside,Ten.frame]
  · rw [he]; simp [Ten.inside,Ten.frame]

def InFamily (Q : Fin 10 → Square) : Prop :=
  ∃ α : ℝ, ∃ p : Parameters, ∃ σ : Equiv.Perm (Fin 10),
    ∀ i, center (turn α (Q (σ i))) = p.sites i ∧ aligned (turn α (Q (σ i)))

theorem fits_family {Q : Fin 10 → Square} (α : ℝ)
    (hf : Fits (fun i => turn α (Q i))) : InFamily Q := by
  obtain ⟨p,hp⟩ := hf
  choose j hj using hp
  have hinj : Function.Injective j := by
    intro i k h
    apply p.distinct
    rw [← (hj i).1,← (hj k).1,h]
  exact ⟨α,p,Equiv.ofBijective j hinj.bijective_of_finite,hj⟩

theorem family_of_eight {Q : Fin 10 → Square} (P : Packing Q (9/2))
    (count : (wideSet Q).card = 8) : InFamily Q := by
  classical
  obtain ⟨α,hc,he,hn⟩ := eight P _ count (wide_extremal P count)
  have S : Spokes (fun i => turn α (Q i)) (wideSet Q) := ⟨hc,he,hn⟩
  have hcard : (narrowSet Q).card = 2 := by have := narrow_wide Q; omega
  obtain ⟨i,j,hne,hij⟩ := card_eq_two.mp hcard
  have nmem (k) (h : k ∈ narrowSet Q) : k ∉ wideSet Q ∧ TenMeasure.Inner (turn α (Q k)) := by
    have hq : Narrow (Q k) := (mem_filter.mp h).2
    refine ⟨fun hh => ?_,hq.1⟩
    exact (mem_filter.mp hh).2 hq
  obtain ⟨hi,hin⟩ := nmem i (by simp [hij])
  obtain ⟨hj,hjn⟩ := nmem j (by simp [hij])
  obtain ⟨β,hb⟩ := fits_rotated (turn_packing P α) S hi hj hin hjn hne
  simp only [turn_turn] at hb
  exact fits_family _ hb

theorem classify_of_three (h : ThreeExcluded) {Q : Fin 10 → Square}
    (P : Packing Q (9/2)) : InFamily Q := by
  rcases ten_cases P with ⟨_,he⟩|⟨hn,_,he⟩
  · exact family_of_eight P he
  · exact (h Q P hn he).elim

theorem shape_of_eight {Q : Fin 10 → Square} (P : Packing Q (9/2))
    (count : (wideSet Q).card = 8) :
    ∃ α : ℝ, ∃ p : Parameters, ∃ σ : Equiv.Perm (Fin 10),
      ∀ i z, (Q (σ i)).closed z ↔ Ten.closed (p.sites i) 0 (frame α z) := by
  obtain ⟨α,p,σ,h⟩ := family_of_eight P count
  refine ⟨α,p,σ,fun i z => ?_⟩
  rw [← turned_closed α, aligned_closed (h i).2, (h i).1]
  simp only [Ten.closed,Ten.frame,cos_zero,sin_zero,mul_one,mul_zero,add_zero,sub_zero]

end
end Twelve.TenClass
