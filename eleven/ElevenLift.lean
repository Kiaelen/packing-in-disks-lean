module

public import ElevenOrdering
public import ElevenNormalize

@[expose] public section

/-!
# Lifting the cyclic order

All directions are first reduced into [0,2π). For a directed gap
beginning at α, each outer tile before α is moved forward one turn.
Half-open intervals assign all boundary ties consistently.
-/
namespace ElevenPilot
open Twelve Real Finset
noncomputable section
open scoped Classical

structure Scene (Q : Fin 11 → Square) (s : ℝ) : Prop where
  norm : ∀ i, Normalized (Q i)
  wall : ∀ i, (Q i).far ≤ s
  sep : ∀ i j, i ≠ j → ∀ z, (Q i).inside z → ¬(Q j).inside z
  base : ∀ i, 0 ≤ direction (Q i) ∧ direction (Q i) < 2*π

def outside (Q : Fin 11 → Square) := univ.filter fun i => ¬Inner (Q i)
def rank (Q : Fin 11 → Square) (i : Fin 11) :=
  ((outside Q).filter fun j => direction (Q j) < direction (Q i)).card

def forward (a : ℝ) (o : Square) : Square :=
  if direction o < a then jump o 1 else o

def block (Q : Fin 11 → Square) (i j : Fin 11) (k : ℤ) :=
  (outside Q).filter fun l =>
    direction (forward (direction (Q i)) (Q l)) < direction (jump (Q j) k)

variable {Q : Fin 11 → Square} {s : ℝ} {i j : Fin 11}

theorem outside_card (Q : Fin 11 → Square) :
    countIn Q + (outside Q).card = 11 := by
  unfold countIn outside
  rw [card_filter_add_card_filter_not,card_univ,Fintype.card_fin]

theorem mem_outside (l : Fin 11) : l ∈ outside Q ↔ ¬Inner (Q l) := by simp only
  [outside,mem_filter,mem_univ,true_and]

theorem obtain_scene (p : Packing Q s) (hs : s ≤ (1107/500)^2) :
    ∃ Y : Fin 11 → Square, Scene Y s ∧ countIn Y = countIn Q := by
  obtain ⟨Z,P,hz,hc,_⟩ := normalize_general p hs
  have shift (i : Fin 11) : ∃ k : ℤ,
      0 ≤ direction (jump (Z i) k) ∧ direction (jump (Z i) k) < 2*π := by
    obtain ⟨m,ha,_⟩ := existsUnique_sub_zsmul_mem_Ico
      (show 0 < 2*π by positivity) (direction (Z i)) 0
    refine ⟨-m,?_⟩
    simpa only [jump_direction,Int.cast_neg,neg_mul,←sub_eq_add_neg,zsmul_eq_mul,
      Set.mem_Ico,zero_add] using ha
  choose k hk using shift
  refine ⟨fun i => jump (Z i) (k i),⟨fun i => (hz i).jump _,fun i =>
    (containment (Z i) _).mp (P.1 i),?_,hk⟩,?_⟩
  · intro i j hij z hi hj
    exact P.2 i j hij z ((jump_inside _ _ _).mp hi) ((jump_inside _ _ _).mp hj)
  · simpa only [countIn,jump_inner] using hc

theorem forward_inside (a : ℝ) (q : Square) (z : Point) :
    (forward a q).inside z ↔ q.inside z := by
  unfold forward
  split
  · exact jump_inside _ _ _
  · rfl

theorem forward_inner (a : ℝ) (q : Square) : Inner (forward a q) ↔ Inner q := by
  unfold forward
  split <;> rfl

theorem forward_norm (a : ℝ) {q : Square} (h : Normalized q) : Normalized (forward a q) := by
  unfold forward
  split
  · exact h.jump _
  · exact h

theorem forward_far (a : ℝ) (q : Square) : (forward a q).far = q.far := by
  unfold forward
  split <;> rfl

theorem Scene.forward_range (P : Scene Q s) (i l : Fin 11) :
    direction (Q i) ≤ direction (forward (direction (Q i)) (Q l)) ∧
    direction (forward (direction (Q i)) (Q l)) < direction (Q i) + 2*π := by
  unfold forward
  split
  · next h =>
    rw [jump_direction,Int.cast_one,one_mul]
    constructor <;> linarith [(P.base i).2,(P.base l).1]
  · next h =>
    constructor <;> linarith [(P.base i).1,(P.base l).2]

theorem rank_mono (h : direction (Q i) ≤ direction (Q j)) : rank Q i ≤ rank Q j := by
  apply card_le_card
  intro l hl
  exact mem_filter.mpr ⟨(mem_filter.mp hl).1,((mem_filter.mp hl).2).trans_le h⟩

theorem rank_bound (Q : Fin 11 → Square) (i : Fin 11) : rank Q i ≤ (outside Q).card :=
  card_le_card (filter_subset _ _)

private theorem indicators (a b x : ℝ) (hb : 0 ≤ b ∧ b < 2*π)
    (hx : 0 ≤ x ∧ x < 2*π) (k : ℤ) (hk : k=0 ∧ a ≤ b ∨ k=1 ∧ b ≤ a) :
    (if x<a then (1:ℕ) else 0) +
      (if (if x<a then x+2*π else x) < b+k*(2*π) then 1 else 0) =
    (if x<b then 1 else 0) + (if k=1 then 1 else 0) := by
  rcases hk with ⟨rfl,h⟩ | ⟨rfl,h⟩
  all_goals
    norm_num
    split_ifs <;> first | rfl | linarith [hb.1,hb.2,hx.1,hx.2]

theorem Scene.count_block (P : Scene Q s) {k : ℤ}
    (hk : k=0 ∧ direction (Q i) ≤ direction (Q j) ∨
      k=1 ∧ direction (Q j) ≤ direction (Q i)) :
    rank Q i + (block Q i j k).card = rank Q j + (if k=1 then (outside Q).card else 0) := by
  have he (l : Fin 11) :
      direction (forward (direction (Q i)) (Q l)) =
      if direction (Q l) < direction (Q i) then direction (Q l) + 2*π else direction (Q l) := by
    unfold forward
    split <;> simp only [jump_direction,Int.cast_one,one_mul]
  have h := sum_congr (s₁:=outside Q) rfl
    (fun l _ => indicators _ _ _ (P.base j) (P.base l) k hk)
  rw [sum_add_distrib,sum_add_distrib] at h
  simp only [Finset.sum_boole,Nat.cast_id,Finset.filter_const,apply_ite Finset.card,card_empty] at h
  simpa only [rank,block,he,jump_direction] using h

theorem select_inner {n : ℕ} (hc : countIn Q = n) :
    ∃ g : Fin n → Fin 11, Function.Injective g ∧ (∀ i, Inner (Q (g i))) ∧
      Monotone (fun i => direction (Q (g i))) := by
  obtain ⟨g,hi,hm,hd⟩ := sorted_indices (fun i => direction (Q i))
    (univ.filter fun i => Inner (Q i)) (show n ≤ countIn Q from hc.ge)
  exact ⟨g,hi,fun i => (mem_filter.mp (hm i)).2,hd⟩

end
end ElevenPilot
