module

public import ElevenLift

@[expose] public section

/-! ## Exact gap counts with outer witnesses -/
namespace ElevenPilot
open Twelve Real Finset
noncomputable section
open scoped Classical

/-- The four adjacent gaps and all four two-step paths, with their
actual intervening outer witnesses. -/
structure FourCyclePlus (q t u v : Square) (a b c d : ℕ) : Prop where
  adjacent : FourCycle q t u v a b c d
  qu : Gap q u (a+b)
  tv : Gap t v (b+c)
  uq : Gap u (jump q 1) (c+d)
  vt : Gap v (jump t 1) (d+a)

/-- A single set of eight lifted outer squares for all three gaps.
All pair constraints and the original squared-radius bound survive. -/
structure ThreeCore (q t u : Square) (O : Fin 8 → Square) (s : ℝ) (a b c : ℕ) : Prop where
  cycle : ThreeCycle q t u a b c
  sum : a+b+c=8
  farQ : q.far ≤ s
  farT : t.far ≤ s
  farU : u.far ≤ s
  farO : ∀ i, (O i).far ≤ s
  norm : ∀ i, Normalized (O i)
  outer : ∀ i, ¬Inner (O i)
  qo : ∀ i z, q.inside z → ¬(O i).inside z
  toOuter : ∀ i z, t.inside z → ¬(O i).inside z
  uo : ∀ i z, u.inside z → ¬(O i).inside z
  sep : ∀ i j, i ≠ j → ∀ z, (O i).inside z → ¬(O j).inside z
  ordered : Monotone (fun i => direction (O i))
  range : ∀ i, direction q ≤ direction (O i) ∧ direction (O i) < direction q + 2*π
  beforeT : ∀ i, direction (O i) < direction t ↔ i.val < a
  beforeU : ∀ i, direction (O i) < direction u ↔ i.val < a+b

variable {Q : Fin 11 → Square} {s : ℝ} {i j : Fin 11}

theorem jump_zero (q : Square) : jump q 0 = q := by simp [jump]

theorem Scene.forward_sep (P : Scene Q s) (a : ℝ) {l r : Fin 11} (h : l ≠ r) :
    ∀ z, (forward a (Q l)).inside z → ¬(forward a (Q r)).inside z :=
  fun z hl hr => P.sep l r h z ((forward_inside _ _ _).mp hl) ((forward_inside _ _ _).mp hr)

theorem Scene.inner_sep (P : Scene Q s) (a : ℝ)
    {l : Fin 11} (hi : Inner (Q i)) (hl : l ∈ outside Q) :
    ∀ z, (Q i).inside z → ¬(forward a (Q l)).inside z := by
  have hne : i ≠ l := by
    intro e
    subst l
    exact (mem_outside _).mp hl hi
  exact fun z h hr => P.sep i l hne z h ((forward_inside _ _ _).mp hr)

theorem Scene.gap (P : Scene Q s) (H : NoSeven) {k : ℤ}
    (hi : Inner (Q i)) (hj : Inner (Q j)) (hne : i ≠ j)
    (hij : direction (Q i) ≤ direction (jump (Q j) k)) :
    Gap (Q i) (jump (Q j) k) (block Q i j k).card ∧
      (outside Q).card ≤ (block Q i j k).card + 6 := by
  let O := fun l => forward (direction (Q i)) (Q l)
  have nj := (P.norm j).jump k
  have hsep : ∀ z, (Q i).inside z → ¬(jump (Q j) k).inside z :=
    fun z h h' => P.sep i j hne z h ((jump_inside _ _ _).mp h')
  have ho (l : Fin 11) : Normalized (O l) := forward_norm _ (P.norm _)
  have oo (l : Fin 11) (hl : l ∈ outside Q) : ¬Inner (O l) :=
    fun h => (mem_outside _).mp hl ((forward_inner _ _).mp h)
  have ss (l r) (h : l ≠ r) : ∀ z, (O l).inside z → ¬(O r).inside z := P.forward_sep _ h
  have is (l) (hl : l ∈ outside Q) :
      ∀ z, (Q i).inside z → ¬(O l).inside z := P.inner_sep _ hi hl
  have js (l) (hl : l ∈ outside Q) :
      ∀ z, (jump (Q j) k).inside z → ¬(O l).inside z :=
    fun z h => P.inner_sep _ hj hl z ((jump_inside _ _ _).mp h)
  constructor
  · obtain ⟨g,hg,hm,hd⟩ := sorted_indices (fun l => direction (O l)) (block Q i j k) le_rfl
    have hm' (l) := (mem_filter.mp (hm l)).1
    exact ⟨P.norm i,nj,hi,hj,hsep,hij,
      fun l => O (g l),fun _ => ho _,fun l => oo _ (hm' l),fun l => is _ (hm' l),
      fun l => js _ (hm' l),fun l r h => ss _ _ (hg.ne h),
      fun l => (P.forward_range i (g l)).1,fun l => (mem_filter.mp (hm l)).2.le,hd⟩
  · let U := (outside Q).filter fun l => ¬direction (O l) < direction (jump (Q j) k)
    have hin (l) (hl : l ∈ U) := (mem_filter.mp hl).1
    have hh := H.limit (P.norm i) nj hi hj hsep hij U O
      (fun _ _ => ho _) (fun l h => oo l (hin l h)) (fun l _ r _ h => ss l r h)
      (fun l h => is l (hin l h)) (fun l h => js l (hin l h))
      (fun l h => ⟨not_lt.mp (mem_filter.mp h).2,(P.forward_range i l).2.le⟩)
    have hsum : (block Q i j k).card + U.card = (outside Q).card :=
      card_filter_add_card_filter_not _
    omega

theorem Scene.direct (P : Scene Q s) (H : NoSeven)
    (hi : Inner (Q i)) (hj : Inner (Q j)) (hne : i ≠ j)
    (hij : direction (Q i) ≤ direction (Q j)) {m : ℕ}
    (hm : rank Q i + m = rank Q j) :
    Gap (Q i) (Q j) m ∧ (outside Q).card ≤ m + 6 := by
  have he := P.count_block (i:=i) (j:=j) (k:=0) (.inl ⟨rfl,hij⟩)
  norm_num at he
  have hh := P.gap H hi hj hne (k:=0) (by rwa [jump_zero])
  rwa [jump_zero,show (block Q i j 0).card = m by omega] at hh

theorem Scene.wrap (P : Scene Q s) (H : NoSeven)
    (hi : Inner (Q i)) (hj : Inner (Q j)) (hne : i ≠ j)
    (hij : direction (Q j) ≤ direction (Q i)) {m : ℕ}
    (hm : rank Q i + m = rank Q j + (outside Q).card) :
    Gap (Q i) (jump (Q j) 1) m ∧ (outside Q).card ≤ m + 6 := by
  have he := P.count_block (i:=i) (j:=j) (k:=1) (.inr ⟨rfl,hij⟩)
  rw [ite_eq_left rfl] at he
  have hh := P.gap H hi hj hne (k:=1) (by
    rw [jump_direction,Int.cast_one,one_mul]
    linarith only [(P.base i).2,(P.base j).1])
  rwa [show (block Q i j 1).card = m by omega] at hh

end
end ElevenPilot
