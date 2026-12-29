module

public import ElevenCore
public import ElevenFourCases
public import ElevenOuterGap
public import ElevenSeven
public import RadialEleven

@[expose] public section

/-!
# The six remaining patterns for eleven squares

This reduction is unconditional for squared radii at most (1107/500)^2.
It leaves the feasibility of the listed patterns open. In the two
three-inner cases all pair constraints survive on the same lifted
squares, with the original squared radius. In the four-inner cases
the conclusion records all twelve directed paths.
-/
namespace ElevenPilot
open Twelve Real
noncomputable section

private theorem eight_neighbors {O : Fin 8 → Square} {q : Square}
    (hq : q.far ≤ (1107/500)^2) (iq : Inner q)
    (ho : ∀ i, (O i).far ≤ (1107/500)^2) (oo : ∀ i, ¬Inner (O i))
    (hs : ∀ i j, i ≠ j → ∀ z, (O i).inside z → ¬(O j).inside z)
    (h : ∀ i z, q.inside z → ¬(O i).inside z) : xmax q < 21/25 := by
  let Y : Fin 9 → Square := Fin.cons q O
  have h0 : Y 0 = q := rfl
  have hn (i : Fin 8) : Y i.succ = O i := by simp only [Y,Fin.cons_succ]
  have P : Packing Y ((1107/500)^2) := by
    constructor
    · intro i
      apply (containment _ _).mpr
      cases i using Fin.cases
      · exact hq
      · rw [hn]; exact ho _
    · intro i j hij
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (hij rfl).elim
      · rw [h0,hn]; exact h _
      · rw [hn,h0]; exact fun z hz hq => h _ z hq hz
      · rw [hn,hn]
        exact hs _ _ (fun e => hij (congrArg Fin.succ e))
  by_contra! he
  have hh := budget P schthree
  rw [Fin.sum_univ_succ,h0,total_three] at hh
  simp only [hn] at hh
  have hu := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => outer_strong (ho i) (oo i))
  norm_num at hh hu
  linarith only [hh,hu,large_bound hq iq he]

theorem ThreeCore.small {q t u : Square} {O : Fin 8 → Square} {s : ℝ} {a b c : ℕ}
    (h : ThreeCore q t u O s a b c) (hs : s ≤ (1107/500)^2) :
    xmax q < 21/25 ∧ xmax t < 21/25 ∧ xmax u < 21/25 := by
  have hh (i) := (h.farO i).trans hs
  exact ⟨eight_neighbors (h.farQ.trans hs) h.cycle.1.innerLeft hh h.outer h.sep h.qo,
    eight_neighbors (h.farT.trans hs) h.cycle.1.innerRight hh h.outer h.sep h.toOuter,
    eight_neighbors (h.farU.trans hs) h.cycle.2.1.innerRight hh h.outer h.sep h.uo⟩

theorem frontier {Q : Fin 11 → Square} {s : ℝ} (p : Packing Q s) (hs : s ≤ (1107/500)^2) :
    (countIn Q = 3 ∧ ∃ q t u O,
      (ThreeCore q t u O s 2 2 4 ∨ ThreeCore q t u O s 2 3 3) ∧
      xmax q < 21/25 ∧ xmax t < 21/25 ∧ xmax u < 21/25) ∨
    (countIn Q = 4 ∧ ∃ q t u v,
      FourCycleAll q t u v 1 1 1 4 ∨ FourCycleAll q t u v 1 1 2 3 ∨
      FourCycleAll q t u v 1 2 1 3 ∨ FourCycleAll q t u v 1 2 2 2) := by
  rcases (radial p hs).1 with h | h
  · obtain ⟨q,t,u,O,he⟩ := core3 Seven.no_seven p hs h
    exact .inl ⟨h,q,t,u,O,he,he.elim (fun h => h.small hs) (fun h => h.small hs)⟩
  · exact .inr ⟨h,all4 Seven.no_seven p hs h⟩

end
end ElevenPilot
