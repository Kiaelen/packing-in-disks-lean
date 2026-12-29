module
public import StableRows
public import SparseDual

@[expose] public section
/-!
## A separate error budget for the ten walls

The 62 integer certificates are the same ones used at the exact radius.
Under a putative violation, the change in squared radius costs at most
440625000 times the motion norm on the ten wall inequalities. The 23
pair inequalities pay only the common fee of 4000006. The signed rows
and their residuals can therefore be checked by integer reduction.
-/
namespace LocalEleven.Fine
open ElevenRoot Quadratic Finset Cone
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def charge (i : Fin 33) : ℤ := if i.val < 10 then 444625006 else 4000006

def toll (b : Fin 33 → ℤ) := total fun i => b i * charge i

open Multiplier

def columns : Fin 31 → Column 33 :=
  ![[(0, -79049178468), (10, 20000000000), (11, 20000000000)],
    [(0, 39914378905), (12, -20000000000), (13, -20000000000)],
    [(0, -19567399781), (10, 9600000547), (11, -8753505453), (12, 9599999234), (13, -9556650766)],
    [(10, -20000000000), (11, -20000000000), (14, 20000000000), (15, 20000000000)],
    [(18, 20000000000), (19, 20000000000), (29, -20000000000)],
    [(10, -8753506116), (11, 9599999884), (14, -9599999884), (15, 3796316116), (18, 7266744766), (19, -9599999234), (29, -295024434)],
    [(1, -78962479959), (28, 18379628214)],
    [(1, -40085621095), (12, 20000000000), (13, 20000000000), (28, -7886017163)],
    [(1, 19438429432), (12, -9556649980), (13, 9600000020), (28, -5246805526)],
    [(2, 85541535586), (3, 66736732138), (26, -9402401724), (27, -9402401724)],
    [(2, -22903623062), (3, -58207721511), (26, -17652049224), (27, -17652049224), (30, 20000000000)],
    [(2, 33133311546), (3, -33133311546), (26, -968259546), (27, -9599999546), (30, 4124823750)],
    [(4, -15635375302), (5, -52394631731), (16, 7886017163), (17, 7886017163), (28, -18379628214), (31, 18379628214)],
    [(4, -87163440151), (5, -71391405825), (16, 18379628214), (17, 18379628214), (28, 7886017163), (31, -7886017163)],
    [(4, 33133311546), (5, -33133311546), (16, 8940936000), (17, -9600000000), (28, -7032871593), (31, 2183666739)],
    [(6, 45617333063), (20, -20000000000), (21, -20000000000)],
    [(6, 75901180387), (22, -20000000000), (23, -20000000000)],
    [(6, -15141923662), (20, 6746906193), (21, -9599999807), (22, 9599999469), (23, 8066743469)],
    [(14, -20000000000), (15, -20000000000), (24, 20000000000), (25, 20000000000)],
    [(16, -7886017163), (17, -7886017163), (32, 17652049224)],
    [(16, -18379628214), (17, -18379628214), (29, 20000000000), (32, -9402401724)],
    [(16, -9600000333), (17, 8940935667), (29, 5246805526), (32, -9124432962)],
    [(7, -34382666937), (20, 20000000000), (21, 20000000000)],
    [(7, 81607367769), (18, -20000000000), (19, -20000000000)],
    [(7, 23612350416), (18, -9600000531), (19, 7266743469), (20, -9599999884), (21, 6746906116)],
    [(8, 80950821532), (24, -20000000000), (25, -20000000000)],
    [(8, 35901180387), (22, 20000000000), (23, 20000000000), (30, -20000000000)],
    [(8, 22524820573), (22, 8066744766), (23, 9600000766), (24, -6649409807), (25, 7550590193), (30, -5356692197)],
    [(9, 29276783648), (26, 9402401724), (27, 9402401724), (31, -18379628214), (32, -17652049224)],
    [(9, -83575117105), (26, 17652049224), (27, 17652049224), (31, 7886017163), (32, 9402401724)],
    [(9, -2565051281), (26, -9600000719), (27, -968260719), (31, 9124432962), (32, 2155930174)]]

theorem coefficients : ∀ i r, factor r (columns i) = A r i := by decide +kernel

def checkError (b : Fin 33 → ℤ) (j : Fin 31) (s : ℤ) :=
  total fun i => |(if i=j then s else 0) - applyCol b (columns i)|

theorem checkError_eq (b : Fin 33 → ℤ) (j : Fin 31) (s : ℤ) :
    checkError b j s = discrepancy A b j s := by
  simp only [checkError, applyCol_eq, coefficients, discrepancy, total_sum]

def valid (b : Fin 33 → ℤ) (j : Fin 31) (s : ℤ) : Bool :=
  decide ((∀ i, 0 ≤ b i) ∧ checkError b j s + toll b < |s|)

/-- The two sign certificates are consecutive in the original table. -/
private theorem dual0 : valid (cert 0) 0 F = true ∧
    valid (cert 1) 0 (-F) = true := by decide +kernel

private theorem dual1 : valid (cert 2) 1 F = true ∧
    valid (cert 3) 1 (-F) = true := by decide +kernel

private theorem dual2 : valid (cert 4) 2 F = true ∧
    valid (cert 5) 2 (-F) = true := by decide +kernel

private theorem dual3 : valid (cert 6) 3 F = true ∧
    valid (cert 7) 3 (-F) = true := by decide +kernel

private theorem dual4 : valid (cert 8) 4 F = true ∧
    valid (cert 9) 4 (-F) = true := by decide +kernel

private theorem dual5 : valid (cert 10) 5 F = true ∧
    valid (cert 11) 5 (-F) = true := by decide +kernel

private theorem dual6 : valid (cert 12) 6 F = true ∧
    valid (cert 13) 6 (-F) = true := by decide +kernel

private theorem dual7 : valid (cert 14) 7 F = true ∧
    valid (cert 15) 7 (-F) = true := by decide +kernel

private theorem dual8 : valid (cert 16) 8 F = true ∧
    valid (cert 17) 8 (-F) = true := by decide +kernel

private theorem dual9 : valid (cert 18) 9 F = true ∧
    valid (cert 19) 9 (-F) = true := by decide +kernel

private theorem dual10 : valid (cert 20) 10 F = true ∧
    valid (cert 21) 10 (-F) = true := by decide +kernel

private theorem dual11 : valid (cert 22) 11 F = true ∧
    valid (cert 23) 11 (-F) = true := by decide +kernel

private theorem dual12 : valid (cert 24) 12 F = true ∧
    valid (cert 25) 12 (-F) = true := by decide +kernel

private theorem dual13 : valid (cert 26) 13 F = true ∧
    valid (cert 27) 13 (-F) = true := by decide +kernel

private theorem dual14 : valid (cert 28) 14 F = true ∧
    valid (cert 29) 14 (-F) = true := by decide +kernel

private theorem dual15 : valid (cert 30) 15 F = true ∧
    valid (cert 31) 15 (-F) = true := by decide +kernel

private theorem dual16 : valid (cert 32) 16 F = true ∧
    valid (cert 33) 16 (-F) = true := by decide +kernel

private theorem dual17 : valid (cert 34) 17 F = true ∧
    valid (cert 35) 17 (-F) = true := by decide +kernel

private theorem dual18 : valid (cert 36) 18 F = true ∧
    valid (cert 37) 18 (-F) = true := by decide +kernel

private theorem dual19 : valid (cert 38) 19 F = true ∧
    valid (cert 39) 19 (-F) = true := by decide +kernel

private theorem dual20 : valid (cert 40) 20 F = true ∧
    valid (cert 41) 20 (-F) = true := by decide +kernel

private theorem dual21 : valid (cert 42) 21 F = true ∧
    valid (cert 43) 21 (-F) = true := by decide +kernel

private theorem dual22 : valid (cert 44) 22 F = true ∧
    valid (cert 45) 22 (-F) = true := by decide +kernel

private theorem dual23 : valid (cert 46) 23 F = true ∧
    valid (cert 47) 23 (-F) = true := by decide +kernel

private theorem dual24 : valid (cert 48) 24 F = true ∧
    valid (cert 49) 24 (-F) = true := by decide +kernel

private theorem dual25 : valid (cert 50) 25 F = true ∧
    valid (cert 51) 25 (-F) = true := by decide +kernel

private theorem dual26 : valid (cert 52) 26 F = true ∧
    valid (cert 53) 26 (-F) = true := by decide +kernel

private theorem dual27 : valid (cert 54) 27 F = true ∧
    valid (cert 55) 27 (-F) = true := by decide +kernel

private theorem dual28 : valid (cert 56) 28 F = true ∧
    valid (cert 57) 28 (-F) = true := by decide +kernel

private theorem dual29 : valid (cert 58) 29 F = true ∧
    valid (cert 59) 29 (-F) = true := by decide +kernel

private theorem dual30 : valid (cert 60) 30 F = true ∧
    valid (cert 61) 30 (-F) = true := by decide +kernel

theorem dual : ∀ j : Fin 31, ∃ b c, valid b j F = true ∧ valid c j (-F) = true := by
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

end
end LocalEleven.Fine
