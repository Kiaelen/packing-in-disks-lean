module
public import ElevenEndpoints
public import TenTurn

@[expose] public section

/-! # A consistent frame choice for all eleven squares -/
namespace ElevenPilot
open Twelve Twelve.Rigid Twelve.TenArc Real
noncomputable section

private theorem choose_axis (q : Square) :
    ∃ α, aligned (turn α q) ∧
      |(center (turn α q)).2| ≤ (center (turn α q)).1 ∧
      (((center (turn α q)).1 = |q.a| ∧ |(center (turn α q)).2| = |q.b|) ∨
       ((center (turn α q)).1 = |q.b| ∧ |(center (turn α q)).2| = |q.a|)) := by
  obtain ⟨α,ha,hc⟩ := first_quadrant q
  by_cases h : (center (turn α q)).2 ≤ (center (turn α q)).1
  · refine ⟨α,ha,?_⟩
    rcases hc with e|e <;> simp only [e,abs_abs] at h ⊢
    · exact ⟨h,.inl (by simp)⟩
    · exact ⟨h,.inr (by simp)⟩
  · refine ⟨α+π/2,?_⟩
    rw [←turn_turn]
    refine ⟨aligned_add_half_pi ha,?_⟩
    rw [center_add_half_pi]
    rcases hc with e|e <;> simp only [e,abs_abs,abs_neg] at h ⊢
    · exact ⟨le_of_not_ge h,.inr (by simp)⟩
    · exact ⟨le_of_not_ge h,.inl (by simp)⟩

theorem normalize_square (q : Square) (hw : q.far ≤ (1107/500)^2)
    (hd : 1/16 < d2 q) :
    ∃ o : Square, Normalized o ∧ d2 o = d2 q ∧ o.far = q.far ∧
      ∀ z, o.inside z ↔ q.inside z := by
  obtain ⟨α,ha,hxy,hh⟩ := choose_axis q
  let o : Square := ⟨(center (turn α q)).1,(center (turn α q)).2,α⟩
  have hn : |o.b| ≤ o.a := hxy
  have ha0 : 0 ≤ o.a := (abs_nonneg _).trans hn
  have hc : (o.a = |q.a| ∧ |o.b| = |q.b|) ∨ (o.a = |q.b| ∧ |o.b| = |q.a|) := hh
  have e : d2 o = d2 q := by
    unfold d2
    rcases hc with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
      rw [h1,←sq_abs o.b,h2,sq_abs,sq_abs]
    ring
  have f : o.far = q.far := by
    unfold Square.far
    rw [abs_of_nonneg ha0]
    rcases hc with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1,h2]
    ring
  have d : 1/16 < d2 o := hd.trans_eq e.symm
  have hpos : 0 < o.a := by
    unfold d2 at d
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) hn 2,sq_abs o.b]
  have hwall := f.trans_le hw
  unfold Square.far at hwall
  rw [abs_of_nonneg ha0] at hwall
  refine ⟨o,⟨hpos,hn,d,hwall⟩,e,f,?_⟩
  intro z
  rw [← turned_inside α q,aligned_inside ha]
  rfl

theorem normalize_general {Q : Fin 11 → Square} {s : ℝ}
    (p : Packing Q s) (hs : s ≤ (1107/500)^2) :
    ∃ Q' : Fin 11 → Square, Packing Q' s ∧ (∀ i, Normalized (Q' i)) ∧
      countIn Q' = countIn Q ∧ ∀ i z, (Q' i).inside z ↔ (Q i).inside z := by
  classical
  have hw (i) := (containment _ _).mp (p.1 i)
  choose L hn hd hf he using
    fun i => normalize_square (Q i) ((hw i).trans hs) (empty_quarter p hs i)
  refine ⟨L,⟨?_,?_⟩,hn,?_,he⟩
  · exact fun i => (containment _ _).mpr ((hf i).trans_le (hw i))
  · exact fun i j hij z hi hj => p.2 i j hij z ((he i z).mp hi) ((he j z).mp hj)
  · unfold countIn
    apply congrArg Finset.card
    ext i
    rw [Finset.mem_filter,Finset.mem_filter]
    simp only [Inner,hd]

theorem normalize (Q : Fin 11 → Square) (P : Packing Q ((1107/500)^2)) :
    ∃ Q' : Fin 11 → Square, Packing Q' ((1107/500)^2) ∧
      (∀ i, Normalized (Q' i)) ∧ countIn Q' = countIn Q ∧
      ∀ i z, (Q' i).inside z ↔ (Q i).inside z :=
  normalize_general P le_rfl

end
end ElevenPilot
