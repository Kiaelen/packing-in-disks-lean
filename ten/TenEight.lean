module

public import TenAlternate
public import TenArcStrict

@[expose] public section

/-!
# Rigid frame of the eight equality arcs

The spacing and neighbor lemmas first supply one axial square.
Starting at that axis, two consecutive steps give one corner and
the next axis. Applying this four times yields the common frame.
-/
namespace Twelve.TenArc
open Real Ten Rigid
noncomputable section

variable {n : ℕ} {Q : Fin n → Square} {s : ℝ} {U : Finset (Fin n)}

def Successors (Q : Fin n → Square) (U : Finset (Fin n)) : Prop :=
  ∀ ⦃i : Fin n⦄, i ∈ U → ∀ ⦃α⦄, Node (turn α (Q i)) →
    ∃ j ∈ U, (Axial (turn α (Q i)) ∧ Diagonal (turn (α+π/4) (Q j)) 1) ∨
      (Diagonal (turn α (Q i)) 1 ∧ Axial (turn (α+π/4) (Q j)))

theorem successors (h : Packing Q s) (U : Finset (Fin n)) (hcard : U.card = 8)
    (he : ∀ i ∈ U, Extremal (max |(Q i).a| |(Q i).b|) (min |(Q i).a| |(Q i).b|)) :
    Successors Q U := by
  intro i hi α ha
  obtain ⟨j,hj,hne,hb⟩ := next_node h U hcard he hi ha
  rw [← turn_turn] at hb
  refine ⟨j,hj,?_⟩
  rw [← turn_turn]
  exact alternate ((turn_packing h α).2 i j hne.symm) ha hb

def HasAxial (Q : Fin n → Square) (U : Finset (Fin n)) (α : ℝ) : Prop :=
  ∃ i ∈ U, Axial (turn α (Q i))

def HasCenter (Q : Fin n → Square) (U : Finset (Fin n)) (α x y : ℝ) : Prop :=
  ∃ i ∈ U, center (turn α (Q i)) = (x,y) ∧ aligned (turn α (Q i))

theorem first_axis (hn : Successors Q U) (hcard : U.card = 8)
    (he : ∀ i ∈ U, Extremal (max |(Q i).a| |(Q i).b|) (min |(Q i).a| |(Q i).b|)) :
    ∃ α, HasAxial Q U α := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
  obtain ⟨α,ha⟩ := node_exists _ (he i hi)
  obtain ⟨j,hj,hg⟩ := hn hi ha
  rcases hg with ⟨hg,_⟩|⟨_,hg⟩
  · exact ⟨α,i,hi,hg⟩
  · exact ⟨α+π/4,j,hj,hg⟩

theorem next_axis (hn : Successors Q U) {α : ℝ} (ha : HasAxial Q U α) :
    HasCenter Q U α 1 1 ∧ HasAxial Q U (α+π/2) := by
  obtain ⟨i,hi,ha⟩ := ha
  obtain ⟨j,hj,hg⟩ := hn hi (α := α) (Or.inl ha)
  have hc : Diagonal (turn (α+π/4) (Q j)) 1 :=
    (hg.resolve_right (fun hh => axial_ne_corner ha hh.1)).2
  obtain ⟨k,hk,hg'⟩ := hn hj (α := α+π/4) (Or.inr (Or.inr hc))
  have hd := (hg'.resolve_left (fun hh => axial_ne_corner hh.1 hc)).2
  rw [show α+π/4+π/4 = α+π/2 by ring] at hd
  rw [← turn_turn] at hc
  exact ⟨⟨j,hj,diag_right hc⟩,⟨k,hk,hd⟩⟩

theorem HasCenter.back {α x y : ℝ} (h : HasCenter Q U (α+π/2) x y) :
    HasCenter Q U α (-y) x := by
  obtain ⟨i,hi,hc,ha⟩ := h
  have ha' := aligned_sub_half_pi ha
  have hc' := center_sub_half_pi (turn (α+π/2) (Q i))
  rw [turn_turn,add_neg_cancel_right] at ha' hc'
  rw [hc] at hc'
  exact ⟨i,hi,hc',ha'⟩

theorem HasAxial.witness {α : ℝ} (h : HasAxial Q U α) :
    ∃ d ∈ Set.Icc (80657/100000 : ℝ) ((√17-1)/2), HasCenter Q U α d 0 := by
  obtain ⟨i,hi,d,hd,hc,ha⟩ := h
  exact ⟨d,hd,i,hi,hc,ha⟩

theorem eight {Q : Fin n → Square} (h : Packing Q (9/2)) (U : Finset (Fin n))
    (hcard : U.card = 8)
    (he : ∀ i ∈ U, Extremal (max |(Q i).a| |(Q i).b|) (min |(Q i).a| |(Q i).b|)) :
    ∃ α,
      (∀ sx sy : ℝ, |sx|=1 → |sy|=1 →
        ∃ i ∈ U, center (turn α (Q i)) = (sx,sy) ∧ aligned (turn α (Q i))) ∧
      (∀ sx : ℝ, |sx|=1 → ∃ j ∈ U, ∃ d ∈ Set.Icc (80657/100000 : ℝ) ((√17-1)/2),
        center (turn α (Q j)) = (sx*d,0) ∧ aligned (turn α (Q j))) ∧
      (∀ sy : ℝ, |sy|=1 → ∃ j ∈ U, ∃ d ∈ Set.Icc (80657/100000 : ℝ) ((√17-1)/2),
        center (turn α (Q j)) = (0,sy*d) ∧ aligned (turn α (Q j))) := by
  have hn := successors h U hcard he
  obtain ⟨α,ha⟩ := first_axis hn hcard he
  obtain ⟨c₀,hb⟩ := next_axis hn ha
  obtain ⟨c₁,hc⟩ := next_axis hn hb
  obtain ⟨c₂,hd⟩ := next_axis hn hc
  have c₃ := (next_axis hn hd).1
  refine ⟨α,?_,?_,?_⟩
  · intro x y hx hy
    rcases (abs_eq zero_le_one).mp hx with rfl|rfl <;>
      rcases (abs_eq zero_le_one).mp hy with rfl|rfl
    · exact c₀
    · simpa only [HasCenter,neg_neg] using c₃.back.back.back
    · exact c₁.back
    · exact c₂.back.back
  · intro x hx
    rcases (abs_eq zero_le_one).mp hx with rfl|rfl
    · obtain ⟨d,h₁,i,hi,hc'⟩ := ha.witness
      exact ⟨i,hi,d,h₁,by simpa only [one_mul] using hc'⟩
    · obtain ⟨d,h₁,hc'⟩ := hc.witness
      obtain ⟨i,hi,hi'⟩ := hc'.back.back
      exact ⟨i,hi,d,h₁,by simpa only [neg_one_mul,neg_zero] using hi'⟩
  · intro y hy
    rcases (abs_eq zero_le_one).mp hy with rfl|rfl
    · obtain ⟨d,h₁,hc'⟩ := hb.witness
      obtain ⟨i,hi,hi'⟩ := hc'.back
      exact ⟨i,hi,d,h₁,by simpa only [one_mul,neg_zero] using hi'⟩
    · obtain ⟨d,h₁,hc'⟩ := hd.witness
      obtain ⟨i,hi,hi'⟩ := hc'.back.back.back
      exact ⟨i,hi,d,h₁,by simpa only [neg_one_mul,neg_zero] using hi'⟩

end
end Twelve.TenArc
