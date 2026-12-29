module
public import LocalData
@[expose] public section
namespace LocalEleven
open Quadratic ElevenRoot
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/- The dual checker verifies the nonnegativity and residuals of two
signed conic combinations per coordinate, with integer arithmetic. -/
theorem dual0 :
    Cone.validRow A (cert 0) 0 F E = true ∧
    Cone.validRow A (cert 1) 0 (-F) E = true := by decide +kernel

theorem dual1 :
    Cone.validRow A (cert 2) 1 F E = true ∧
    Cone.validRow A (cert 3) 1 (-F) E = true := by decide +kernel

theorem dual2 :
    Cone.validRow A (cert 4) 2 F E = true ∧
    Cone.validRow A (cert 5) 2 (-F) E = true := by decide +kernel

theorem dual3 :
    Cone.validRow A (cert 6) 3 F E = true ∧
    Cone.validRow A (cert 7) 3 (-F) E = true := by decide +kernel

theorem dual4 :
    Cone.validRow A (cert 8) 4 F E = true ∧
    Cone.validRow A (cert 9) 4 (-F) E = true := by decide +kernel

theorem dual5 :
    Cone.validRow A (cert 10) 5 F E = true ∧
    Cone.validRow A (cert 11) 5 (-F) E = true := by decide +kernel

theorem dual6 :
    Cone.validRow A (cert 12) 6 F E = true ∧
    Cone.validRow A (cert 13) 6 (-F) E = true := by decide +kernel

theorem dual7 :
    Cone.validRow A (cert 14) 7 F E = true ∧
    Cone.validRow A (cert 15) 7 (-F) E = true := by decide +kernel

theorem dual8 :
    Cone.validRow A (cert 16) 8 F E = true ∧
    Cone.validRow A (cert 17) 8 (-F) E = true := by decide +kernel

theorem dual9 :
    Cone.validRow A (cert 18) 9 F E = true ∧
    Cone.validRow A (cert 19) 9 (-F) E = true := by decide +kernel

theorem dual10 :
    Cone.validRow A (cert 20) 10 F E = true ∧
    Cone.validRow A (cert 21) 10 (-F) E = true := by decide +kernel

theorem dual11 :
    Cone.validRow A (cert 22) 11 F E = true ∧
    Cone.validRow A (cert 23) 11 (-F) E = true := by decide +kernel

theorem dual12 :
    Cone.validRow A (cert 24) 12 F E = true ∧
    Cone.validRow A (cert 25) 12 (-F) E = true := by decide +kernel

theorem dual13 :
    Cone.validRow A (cert 26) 13 F E = true ∧
    Cone.validRow A (cert 27) 13 (-F) E = true := by decide +kernel

theorem dual14 :
    Cone.validRow A (cert 28) 14 F E = true ∧
    Cone.validRow A (cert 29) 14 (-F) E = true := by decide +kernel

theorem dual15 :
    Cone.validRow A (cert 30) 15 F E = true ∧
    Cone.validRow A (cert 31) 15 (-F) E = true := by decide +kernel

theorem dual16 :
    Cone.validRow A (cert 32) 16 F E = true ∧
    Cone.validRow A (cert 33) 16 (-F) E = true := by decide +kernel

theorem dual17 :
    Cone.validRow A (cert 34) 17 F E = true ∧
    Cone.validRow A (cert 35) 17 (-F) E = true := by decide +kernel

theorem dual18 :
    Cone.validRow A (cert 36) 18 F E = true ∧
    Cone.validRow A (cert 37) 18 (-F) E = true := by decide +kernel

theorem dual19 :
    Cone.validRow A (cert 38) 19 F E = true ∧
    Cone.validRow A (cert 39) 19 (-F) E = true := by decide +kernel

theorem dual20 :
    Cone.validRow A (cert 40) 20 F E = true ∧
    Cone.validRow A (cert 41) 20 (-F) E = true := by decide +kernel

theorem dual21 :
    Cone.validRow A (cert 42) 21 F E = true ∧
    Cone.validRow A (cert 43) 21 (-F) E = true := by decide +kernel

theorem dual22 :
    Cone.validRow A (cert 44) 22 F E = true ∧
    Cone.validRow A (cert 45) 22 (-F) E = true := by decide +kernel

theorem dual23 :
    Cone.validRow A (cert 46) 23 F E = true ∧
    Cone.validRow A (cert 47) 23 (-F) E = true := by decide +kernel

theorem dual24 :
    Cone.validRow A (cert 48) 24 F E = true ∧
    Cone.validRow A (cert 49) 24 (-F) E = true := by decide +kernel

theorem dual25 :
    Cone.validRow A (cert 50) 25 F E = true ∧
    Cone.validRow A (cert 51) 25 (-F) E = true := by decide +kernel

theorem dual26 :
    Cone.validRow A (cert 52) 26 F E = true ∧
    Cone.validRow A (cert 53) 26 (-F) E = true := by decide +kernel

theorem dual27 :
    Cone.validRow A (cert 54) 27 F E = true ∧
    Cone.validRow A (cert 55) 27 (-F) E = true := by decide +kernel

theorem dual28 :
    Cone.validRow A (cert 56) 28 F E = true ∧
    Cone.validRow A (cert 57) 28 (-F) E = true := by decide +kernel

theorem dual29 :
    Cone.validRow A (cert 58) 29 F E = true ∧
    Cone.validRow A (cert 59) 29 (-F) E = true := by decide +kernel

theorem dual30 :
    Cone.validRow A (cert 60) 30 F E = true ∧
    Cone.validRow A (cert 61) 30 (-F) E = true := by decide +kernel

theorem all_duals : ∀ j : Fin 31, ∃ b c, Cone.validRow A b j F E = true ∧
    Cone.validRow A c j (-F) E = true := by
  intro j
  fin_cases j
  · exact ⟨_,_,dual0⟩
  · exact ⟨_,_,dual1⟩
  · exact ⟨_,_,dual2⟩
  · exact ⟨_,_,dual3⟩
  · exact ⟨_,_,dual4⟩
  · exact ⟨_,_,dual5⟩
  · exact ⟨_,_,dual6⟩
  · exact ⟨_,_,dual7⟩
  · exact ⟨_,_,dual8⟩
  · exact ⟨_,_,dual9⟩
  · exact ⟨_,_,dual10⟩
  · exact ⟨_,_,dual11⟩
  · exact ⟨_,_,dual12⟩
  · exact ⟨_,_,dual13⟩
  · exact ⟨_,_,dual14⟩
  · exact ⟨_,_,dual15⟩
  · exact ⟨_,_,dual16⟩
  · exact ⟨_,_,dual17⟩
  · exact ⟨_,_,dual18⟩
  · exact ⟨_,_,dual19⟩
  · exact ⟨_,_,dual20⟩
  · exact ⟨_,_,dual21⟩
  · exact ⟨_,_,dual22⟩
  · exact ⟨_,_,dual23⟩
  · exact ⟨_,_,dual24⟩
  · exact ⟨_,_,dual25⟩
  · exact ⟨_,_,dual26⟩
  · exact ⟨_,_,dual27⟩
  · exact ⟨_,_,dual28⟩
  · exact ⟨_,_,dual29⟩
  · exact ⟨_,_,dual30⟩

theorem annihilate (x : Vec 31)
    (h : ∀ i, -(E:ℝ)*dist x 0 ≤ Cone.dot (A i) x) : x = 0 :=
  Cone.collapse (by decide +kernel : 0 < F) all_duals h

end LocalEleven
