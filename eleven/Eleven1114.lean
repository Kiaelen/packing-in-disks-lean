module
public import Eleven1213
public import ElevenTip

@[expose] public section

/-! ## Alternating complementary cuts in the 1,1,1,4 pattern -/
namespace ElevenPilot
open Twelve Real ElevenOuter
noncomputable section

/-- The center of the sole outer square between the second and third
inner squares gives a common anchor for two reflected cuts. Two entire
outer arcs occur between the endpoints left in the four-square gap. -/
theorem no1114 {q t u v : Square} (H : FourCycle q t u v 1 1 1 4) : False := by
  obtain ⟨p,h1,r,h4⟩ := H
  obtain ⟨A,an,ao,al,ar,_,alo,ahi,_⟩ := h1.outer
  obtain ⟨B,bn,bo,bl,br,bsep,blo,bhi,bm⟩ := h4.outer
  have cb := chain_bound bn bo bsep bm (i:=0) (j:=3) (by decide)
  have sepQB : ∀ z, q.inside z → ¬(jump (B 3) (-1)).inside z :=
    fun z hq hb => br 3 z ((jump_inside q 1 z).mpr hq) ((jump_inside (B 3) (-1) z).mp hb)
  have orderB : direction (jump (B 3) (-1)) ≤ direction q := by
    rw [jump_direction]
    have := bhi 3
    rw [jump_direction] at this
    norm_num at this ⊢
    linarith only [this]
  have first := Mixed.arc_cut p.left p.right (an 0) ((bn 3).jump (-1))
    p.innerLeft p.innerRight (ao 0) (mt (jump_inner _ _).mp (bo 3))
    p.separated (al 0) sepQB p.ordered (alo 0) orderB
  have sepVU : ∀ z, v.inside z → ¬ u.inside z := fun z hv hu => r.separated z hu hv
  have second := Mixed.arc_cut (norm_mirror r.right) (norm_mirror r.left)
    (norm_mirror (an 0)) (norm_mirror (bn 0))
    ((inner_mirror v).mpr r.innerRight) ((inner_mirror u).mpr r.innerLeft)
    (mt (inner_mirror (A 0)).mp (ao 0)) (mt (inner_mirror (B 0)).mp (bo 0))
    (sep_mirror sepVU) (sep_mirror (ar 0)) (sep_mirror (bl 0))
    (by rw [direction_mirror,direction_mirror]; exact neg_le_neg r.ordered)
    (by rw [direction_mirror,direction_mirror]; exact neg_le_neg (ahi 0))
    (by rw [direction_mirror,direction_mirror]; exact neg_le_neg (blo 0))
  rw [jump_startpoint] at first
  rw [start_mirror,direction_mirror] at second
  unfold strongWidth at cb
  norm_num at first cb
  linarith only [cb, first, second]

theorem last_two {Q : Fin 11 → Square} {s : ℝ} (p : Packing Q s)
    (hs : s ≤ (1107/500)^2) (hc : countIn Q = 4) :
    ∃ q t u v, FourCycleAll q t u v 1 1 2 3 ∨ FourCycleAll q t u v 1 2 2 2 := by
  obtain ⟨q,t,u,v,h⟩ := reduced4 p hs hc
  refine ⟨q,t,u,v,?_⟩
  rcases h with h | h
  · exact (no1114 h.plus.adjacent).elim
  · exact h

end
end ElevenPilot
