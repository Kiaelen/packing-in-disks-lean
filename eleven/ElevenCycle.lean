module

public import ElevenGap

@[expose] public section

/-! ## Changing the first inner square and reversing angular order -/
namespace ElevenPilot
open Twelve Real
noncomputable section

variable {q t u v : Square} {a b c d : ℕ}

theorem Gap.shift (h : Gap q t a) (k : ℤ) : Gap (jump q k) (jump t k) a := by
  obtain ⟨O,hn,ho,hq,ht,hs,hl,hu,hd⟩ := h.outer
  refine ⟨h.left.jump _,h.right.jump _,h.innerLeft,h.innerRight,?_,?_,
    fun i => jump (O i) k,fun i => (hn i).jump _,ho,?_,?_,?_,?_,?_,?_⟩
  · simpa only [jump_inside] using h.separated
  · rw [jump_direction,jump_direction]; linarith only [h.ordered]
  · simpa only [jump_inside] using hq
  · simpa only [jump_inside] using ht
  · simpa only [jump_inside] using hs
  · intro i; rw [jump_direction,jump_direction]; linarith only [hl i]
  · intro i; rw [jump_direction,jump_direction]; linarith only [hu i]
  · intro i j hij
    dsimp only
    rw [jump_direction,jump_direction]
    exact add_le_add_left (hd hij) _

theorem Gap.reverse (h : Gap q t a) : Gap (mirror t) (mirror q) a := by
  obtain ⟨O,hn,ho,hq,ht,hs,hl,hu,hd⟩ := h.outer
  have hi (q : Square) : Inner (mirror q) ↔ Inner q := by simp only [Inner,d2,mirror,neg_sq]
  refine ⟨norm_mirror h.right,norm_mirror h.left,(hi _).mpr h.innerRight,
    (hi _).mpr h.innerLeft,sep_mirror (fun z ht hq => h.separated z hq ht),?_,
    fun i => mirror (O i.rev),fun i => norm_mirror (hn _),fun i e => ho _ ((hi _).mp e),
    fun i => sep_mirror (ht _),fun i => sep_mirror (hq _),?_,?_,?_,?_⟩
  · rw [direction_mirror,direction_mirror]
    exact neg_le_neg h.ordered
  · intro i j hij
    exact sep_mirror (hs _ _ (Fin.rev_injective.ne hij))
  · intro i; rw [direction_mirror,direction_mirror]; exact neg_le_neg (hu _)
  · intro i; rw [direction_mirror,direction_mirror]; exact neg_le_neg (hl _)
  · intro i j hij
    dsimp only
    rw [direction_mirror,direction_mirror]
    exact neg_le_neg (hd (Fin.rev_le_rev.mpr hij))

theorem ThreeCycle.rotate (h : ThreeCycle q t u a b c) :
    ThreeCycle t u (jump q 1) b c a :=
  ⟨h.2.1,h.2.2,h.1.shift 1⟩

theorem FourCyclePlus.rotate (h : FourCyclePlus q t u v a b c d) :
    FourCyclePlus t u v (jump q 1) b c d a :=
  ⟨⟨h.adjacent.2.1,h.adjacent.2.2.1,h.adjacent.2.2.2,h.adjacent.1.shift 1⟩,
    h.tv,h.uq,h.vt,h.qu.shift 1⟩

theorem mirror_shift (q : Square) : jump (mirror (jump q 1)) 1 = mirror q := by
  simp only [jump,mirror,Int.cast_one,one_mul]
  congr 1
  ring

theorem FourCyclePlus.reverse (h : FourCyclePlus q t u v a b c d) :
    FourCyclePlus (mirror (jump q 1)) (mirror v) (mirror u) (mirror t) d c b a := by
  refine ⟨⟨h.adjacent.2.2.2.reverse,h.adjacent.2.2.1.reverse,h.adjacent.2.1.reverse,?_⟩,
    ?_,?_,?_,?_⟩
  · rw [mirror_shift]; exact h.adjacent.1.reverse
  · rw [Nat.add_comm]; exact h.uq.reverse
  · rw [Nat.add_comm]; exact h.tv.reverse
  · rw [mirror_shift,Nat.add_comm]; exact h.qu.reverse
  · simpa only [mirror_shift,Nat.add_comm a d] using h.vt.reverse.shift 1

end
end ElevenPilot
