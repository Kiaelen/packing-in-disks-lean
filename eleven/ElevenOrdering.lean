module

public import ElevenOrderData

@[expose] public section

/-!
# Ordered outer arcs on a common lifted angular interval

The open arcs are disjoint, and each contains its own center direction.
A telescope therefore charges a complete arc for every intervening
outer square. The argument needs no generic-position assumption.
-/
namespace ElevenPilot
open Twelve Real ElevenOuter Finset
noncomputable section

theorem ordered_arcs {q : Square} (hq : Normalized q) (oq : ¬Inner q) :
    startpoint q < direction q ∧ direction q < endpoint q ∧
    startpoint q + strongWidth ≤ endpoint q ∧
    (∀ t : ℝ, startpoint q < t → t < endpoint q → q.inside (ray r t)) := by
  have h := arc_strong hq.folded (le_of_not_gt oq) hq.wall
  unfold startpoint direction endpoint strongWidth
  refine ⟨by linarith only [h.2.1],by linarith only [h.2.2.1],by linarith only [h.1],?_⟩
  intro t ht ht'
  rw [Square.inside,frame_ray]
  exact h.2.2.2 _ (by linarith) (by linarith)

theorem arc_before {q o : Square} (hq : Normalized q) (ho : Normalized o)
    (oq : ¬Inner q) (oo : ¬Inner o) (h : ∀ z, q.inside z → ¬o.inside z)
    (d : direction q ≤ direction o) : endpoint q ≤ startpoint o := by
  obtain ⟨ha,hb,_,hq'⟩ := ordered_arcs hq oq
  obtain ⟨hc,hd,_,ho'⟩ := ordered_arcs ho oo
  by_contra! hh
  have hspan : max (startpoint q) (startpoint o) < min (endpoint q) (endpoint o) :=
    max_lt_iff.mpr ⟨lt_min_iff.mpr ⟨ha.trans hb,ha.trans_le d |>.trans hd⟩,
      lt_min_iff.mpr ⟨hh,hc.trans hd⟩⟩
  obtain ⟨x,hx,hx'⟩ := exists_between hspan
  exact h _ (hq' x (max_lt_iff.mp hx).1 (lt_min_iff.mp hx').1)
    (ho' x (max_lt_iff.mp hx).2 (lt_min_iff.mp hx').2)

theorem chain_bound {m : ℕ} {O : Fin m → Square}
    (ho : ∀ i, Normalized (O i)) (oo : ∀ i, ¬Inner (O i))
    (hs : ∀ i j, i ≠ j → ∀ z, (O i).inside z → ¬(O j).inside z)
    (hd : Monotone (fun i => direction (O i))) {i j : Fin m} (hij : i < j) :
    endpoint (O i) + ((j.val : ℝ) - i.val - 1)*strongWidth ≤ startpoint (O j) := by
  have step {k l : Fin m} (h : k < l) : endpoint (O k) ≤ startpoint (O l) :=
    arc_before (ho k) (ho l) (oo k) (oo l) (hs k l h.ne) (hd h.le)
  suffices ∀ n : ℕ, ∀ k : Fin m, k.val=n → i < k →
      endpoint (O i) + ((k.val:ℝ)-i.val-1)*strongWidth ≤ startpoint (O k) from
    this _ j rfl hij
  intro n
  induction n with
  | zero => intro k ek h; omega
  | succ n ih =>
    intro k ek h
    by_cases e : i.val=n
    · have hc : (k.val:ℝ) - i.val - 1 = 0 := by rw [ek,e]; push_cast; ring
      rw [hc,zero_mul,add_zero]
      exact step h
    · let l : Fin m := ⟨n,by omega⟩
      have el : l.val=n := rfl
      have hw := (ordered_arcs (ho l) (oo l)).2.2.1
      have he := ih l el (by omega)
      rw [el] at he
      rw [ek]
      push_cast
      linarith only [he,hw,step (show l < k by omega)]

/-- Extract an ordered list of any requested size from a finite set. -/
theorem sorted_indices {I : Type} (f : I → ℝ) {n : ℕ} (U : Finset I) (hn : n ≤ U.card) :
    ∃ g : Fin n → I, Function.Injective g ∧ (∀ i, g i ∈ U) ∧
      Monotone (fun i => f (g i)) := by
  classical
  induction n generalizing U with
  | zero =>
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun {i} => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨a,ha,hm⟩ := exists_min_image U f (card_pos.mp (by omega))
    obtain ⟨g,hi,hg,hs⟩ := ih (U.erase a) (by rw [card_erase_of_mem ha]; omega)
    refine ⟨Fin.cons a g,?_,?_,?_⟩
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact fun _ => rfl
      · next j =>
        simp only [Fin.cons_zero,Fin.cons_succ]
        exact fun e => ((mem_erase.mp (hg j)).1 e.symm).elim
      · next i =>
        simp only [Fin.cons_zero,Fin.cons_succ]
        exact fun e => ((mem_erase.mp (hg i)).1 e).elim
      · next i j =>
        simp only [Fin.cons_succ]
        exact fun e => congrArg Fin.succ (hi e)
    · intro i
      cases i using Fin.cases
      · exact ha
      · next i => simpa only [Fin.cons_succ] using (mem_erase.mp (hg i)).2
    · intro i j h
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact le_rfl
      · next j =>
        simp only [Fin.cons_zero,Fin.cons_succ]
        exact hm (g j) (mem_erase.mp (hg j)).2
      · exact False.elim ((not_le_of_gt (Fin.succ_pos _)) h)
      · next i j =>
        simp only [Fin.cons_succ]
        exact hs (Fin.succ_le_succ_iff.mp h)

theorem NoSeven.limit (H : NoSeven) {q t : Square}
    (hq : Normalized q) (ht : Normalized t) (iq : Inner q) (it : Inner t)
    (qt : ∀ z, q.inside z → ¬t.inside z) (hqt : direction q ≤ direction t)
    {I : Type} (U : Finset I) (O : I → Square)
    (ho : ∀ i ∈ U, Normalized (O i)) (oo : ∀ i ∈ U, ¬Inner (O i))
    (hs : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → ∀ z, (O i).inside z → ¬(O j).inside z)
    (hq' : ∀ i ∈ U, ∀ z, q.inside z → ¬(O i).inside z)
    (ht' : ∀ i ∈ U, ∀ z, t.inside z → ¬(O i).inside z)
    (hd : ∀ i ∈ U, direction t ≤ direction (O i) ∧ direction (O i) ≤ direction q + 2*π) :
    U.card ≤ 6 := by
  by_contra! he
  obtain ⟨g,hg,hmem,hm⟩ := sorted_indices (fun i => direction (O i)) U (show 7 ≤ U.card by omega)
  have span := chain_bound (O := fun i => O (g i)) (fun i => ho _ (hmem i))
    (fun i => oo _ (hmem i)) (fun i j h => hs _ (hmem i) _ (hmem j) (hg.ne h))
    hm (show (0:Fin 7) < 6 by decide)
  have hb : direction (jump (O (g 6)) (-1)) ≤ direction q := by
    rw [jump_direction]
    push_cast
    linarith only [(hd _ (hmem 6)).2]
  have hf := H hq ht (ho _ (hmem 0)) ((ho _ (hmem 6)).jump (-1)) iq it
    (oo _ (hmem 0)) (oo _ (hmem 6)) qt (ht' _ (hmem 0))
    (fun z hz ho => hq' _ (hmem 6) z hz ((jump_inside _ _ _).mp ho))
    hqt (hd _ (hmem 0)).1 hb
  rw [jump_startpoint] at hf
  norm_num [strongWidth] at hf span
  linarith only [hf,span]

end
end ElevenPilot
