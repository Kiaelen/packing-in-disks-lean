module
public import WideSupport
@[expose] public section
namespace LocalEleven
open Quadratic ElevenRoot
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
open SquareGrid
noncomputable section

theorem bounded {ds : Moves} (g : Within ds)
    (i : Fin 11) : Bounded (ds i) (size ds) := by
  have h0 : 0 ≤ size ds := dist_nonneg
  have bound (i) : |vecMove ds i| ≤ size ds := by
    simpa only [size,Pi.zero_apply,sub_zero] using delta_bound (vecMove ds) 0 i
  have ay : |(ds 6).dy| ≤ size ds := by rw [g.height,abs_zero]; exact h0
  have az : |(ds 6).s| ≤ size ds := by rw [g.axis,abs_zero]; exact h0
  fin_cases i
  · exact ⟨g.wide _, bound 0, bound 1, bound 2⟩
  · exact ⟨g.wide _, bound 3, bound 4, bound 5⟩
  · exact ⟨g.wide _, bound 6, bound 7, bound 8⟩
  · exact ⟨g.wide _, bound 9, bound 10, bound 11⟩
  · exact ⟨g.wide _, bound 12, bound 13, bound 14⟩
  · exact ⟨g.wide _, bound 15, bound 16, bound 17⟩
  · exact ⟨g.wide _, bound 18, ay, az⟩
  · exact ⟨g.wide _, bound 19, bound 20, bound 21⟩
  · exact ⟨g.wide _, bound 22, bound 23, bound 24⟩
  · exact ⟨g.wide _, bound 25, bound 26, bound 27⟩
  · exact ⟨g.wide _, bound 28, bound 29, bound 30⟩

structure Attempt (t : Vec 26) (h : ℝ) (ds : Moves) : Prop where
  en : Enclosed t
  ct : Contacts t
  height : Height h
  fix : (ds 6).s = 0
  bd : ∀ i, Bounded (ds i) (size ds)
  pack : Packing (moved t h ds) 1 (t 25)

variable {t : Vec 26} {h : ℝ} {ds : Moves}

theorem Attempt.unit (z : Attempt t h ds) (i : Fin 11) : (board t h i).Unit :=
  units z.ct h i
theorem Attempt.good (z : Attempt t h ds) (i : Fin 11) :
    (wideChart i).Good (board t h i) := wideGood z.en z.height i
theorem Attempt.upper (z : Attempt t h ds) : t 25 ≤ 5/2 := by linarith [radius_bounds z.en]

theorem vec_bound (g : Within ds) : ∀ i, |vecMove ds i| ≤ 1/32 := by
  intro i
  fin_cases i
  · exact g.x 0
  · exact g.y 0
  · exact g.spin 0
  · exact g.x 1
  · exact g.y 1
  · exact g.spin 1
  · exact g.x 2
  · exact g.y 2
  · exact g.spin 2
  · exact g.x 3
  · exact g.y 3
  · exact g.spin 3
  · exact g.x 4
  · exact g.y 4
  · exact g.spin 4
  · exact g.x 5
  · exact g.y 5
  · exact g.spin 5
  · exact g.x 6
  · exact g.x 7
  · exact g.y 7
  · exact g.spin 7
  · exact g.x 8
  · exact g.y 8
  · exact g.spin 8
  · exact g.x 9
  · exact g.y 9
  · exact g.spin 9
  · exact g.x 10
  · exact g.y 10
  · exact g.spin 10

end
end LocalEleven
