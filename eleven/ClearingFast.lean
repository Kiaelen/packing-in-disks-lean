module
public import ClearingSpace
public import ClearingInput

@[expose] public section

/-! ## Single-site contraction

Each new interval must contain the outward-rounded image of the
previous interval. The original box is always allowed. The tests
for different sites are independent and can be used simultaneously.
-/
namespace ElevenPilot.Clearing
open Real Twelve
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

namespace Fast

def covers (c b : Bin) : Bool :=
  decide (c.x≤b.x ∧ c.y≤b.y ∧ c.t≤b.t ∧ b.X≤c.X ∧ b.Y≤c.Y ∧ b.T≤c.T)

theorem covers_ok {b c : Bin} {q : Square} {o : ℝ} (h : b.Contains q o)
    (ok : covers c b=true) : c.Contains q o := by
  obtain ⟨x,y,t,X,Y,T⟩ := of_decide_eq_true ok
  exact ⟨(Int.cast_le.mpr x).trans h.x,(Int.cast_le.mpr y).trans h.y,
    (Int.cast_le.mpr t).trans h.t,h.X.trans (Int.cast_le.mpr X),
    h.Y.trans (Int.cast_le.mpr Y),h.T.trans (Int.cast_le.mpr T)⟩

def contract (i : Index) (b : Bin) : Bin :=
  if i=7 then b else
    let c := push i b
    (facets i).foldl slice (if i=0 then c else disk c)

theorem contract_ok {F : Sites} (h : Outside F) (i : Index) {b : Bin}
    (p : b.Contains (F i) (origin F)) : (contract i b).Contains (F i) (origin F) := by
  unfold contract
  split
  · exact p
  · rename_i hi
    have g := h.ground i
    have w := push_ok h i hi p
    apply facets_ok _ g.rays
    split
    · exact w
    exact disk_ok g w

end Fast

def quick (i : Index) (b c : Bin) : Bool :=
  Fast.covers c b || Fast.covers c (Fast.contract i b)

theorem quick_sound {F : Sites} (h : Outside F) (i : Index) (b c : Bin)
    (hold : b.Contains (F i) (origin F)) (ok : quick i b c=true) :
    c.Contains (F i) (origin F) := by
  rw [quick,Bool.or_eq_true] at ok
  exact ok.elim (Fast.covers_ok hold) (Fast.covers_ok (Fast.contract_ok h i hold))

end
end ElevenPilot.Clearing
