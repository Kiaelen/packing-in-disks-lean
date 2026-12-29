module

public import ElevenSeven
public import ElevenFourCases

@[expose] public section

namespace ElevenPilot
open Twelve Real ElevenOuter
noncomputable section

/-- Two instances of the complementary-gap cut force a contradiction
in the alternating 1,2,1,3 pattern. Only the two- and three-square
gaps need witnesses. -/
theorem no1213 {q t u v : Square} (H : FourCycle q t u v 1 2 1 3) : False := by
  obtain ⟨p,h2,r,h3⟩ := H
  obtain ⟨A,an,ao,al,ar,asep,alo,ahi,am⟩ := h2.outer
  obtain ⟨B,bn,bo,bl,br,bsep,blo,bhi,bm⟩ := h3.outer
  have ca := arc_before (an 0) (an 1) (ao 0) (ao 1)
    (asep 0 1 (by decide)) (am (show 0 ≤ 1 by decide))
  have cb := chain_bound bn bo bsep bm (i:=0) (j:=2) (by decide)
  have sepQB : ∀ z, q.inside z → ¬(jump (B 2) (-1)).inside z :=
    fun z hq hb => br 2 z ((jump_inside q 1 z).mpr hq) ((jump_inside (B 2) (-1) z).mp hb)
  have orderB : direction (jump (B 2) (-1)) ≤ direction q := by
    rw [jump_direction]
    have := bhi 2
    rw [jump_direction] at this
    norm_num at this ⊢
    linarith only [this]
  have first := Seven.no_seven p.left p.right (an 0) ((bn 2).jump (-1))
    p.innerLeft p.innerRight (ao 0) (mt (jump_inner _ _).mp (bo 2))
    p.separated (al 0) sepQB p.ordered (alo 0) orderB
  have second := Seven.no_seven r.left r.right (bn 0) (an 1) r.innerLeft r.innerRight
    (bo 0) (ao 1) r.separated (bl 0) (ar 1) r.ordered (blo 0) (ahi 1)
  rw [jump_startpoint] at first
  unfold strongWidth at cb
  norm_num at first cb
  linarith only [ca, cb, first, second, pi_pos]

theorem reduced4 {Q : Fin 11 → Square} {s : ℝ} (p : Packing Q s)
    (hs : s ≤ (1107/500)^2) (hc : countIn Q = 4) :
    ∃ q t u v, FourCycleAll q t u v 1 1 1 4 ∨ FourCycleAll q t u v 1 1 2 3 ∨
      FourCycleAll q t u v 1 2 2 2 := by
  obtain ⟨q,t,u,v,h⟩ := all4 Seven.no_seven p hs hc
  refine ⟨q,t,u,v,?_⟩
  rcases h with h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact (no1213 h.plus.adjacent).elim
  · exact .inr (.inr h)

end
end ElevenPilot
