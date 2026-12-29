module
public import ClearingBond
public import ClearingGuard
@[expose] public section

/-! The central angular strip, used both for contractions and for initial bounds. -/
namespace ElevenPilot.Clearing
open Real Twelve Short
noncomputable section

def lowerBandRow : Row := Row.item 7 ⟨0,100000000,100000000⟩ 70000000000000
def upperBandRow : Row := Row.item 7 ⟨0,-100000000,-100000000⟩ 31000000000000

variable {A B : Domain} {F : Sites}

theorem lowerBand_holds (h : Source F) : lowerBandRow.Holds F := by
  rw [lowerBandRow,Row.Holds,Row.item_value]
  norm_num [Weight.value,localY,rot]
  linarith only [h.outer.band.1]

theorem upperBand_holds (h : Source F) : upperBandRow.Holds F := by
  rw [upperBandRow,Row.Holds,Row.item_value]
  norm_num [Weight.value,localY,rot]
  linarith only [h.outer.band.2]

def narrowBin (B : Domain) : Domain := fun i =>
  if i=7 then
    let u := B 7
    ⟨u.x,max u.y (-700000-u.T),max u.t (-700000-u.Y),
      u.X,min u.Y (310000-u.t),min u.T (310000-u.y)⟩
  else B i

theorem shrinkStripe (h : Source F) (r : Located B F) : Located (narrowBin B) F := by
  intro i
  unfold narrowBin
  split
  · subst i
    obtain ⟨hx,hy,ht,hX,hY,hT⟩ := r 7
    have b : -700000 ≤ localY (F 7)+rot (F 7) (origin F) ∧
        localY (F 7)+rot (F 7) (origin F) ≤ 310000 := by
      unfold localY rot
      constructor <;> linarith only [h.outer.band.1,h.outer.band.2]
    refine ⟨hx,?_,?_,hX,?_,?_⟩ <;> simp only [Int.cast_max,Int.cast_min,Int.cast_sub,
      Int.cast_neg,Int.cast_ofNat,max_le_iff,le_min_iff]
    · exact ⟨hy,by linarith only [b.1,hT]⟩
    · exact ⟨ht,by linarith only [b.1,hY]⟩
    · exact ⟨hY,by linarith only [b.2,ht]⟩
    · exact ⟨hT,by linarith only [b.2,hy]⟩
  exact r i

theorem Shrinks.narrow (e : immediate A B=true) : Shrinks A (narrowBin B) :=
  fun _ h p => shrinkStripe h (Shrinks.fast e h p)

end
end ElevenPilot.Clearing
