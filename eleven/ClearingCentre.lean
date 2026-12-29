module
public import ClearingFast
public import ClearingBatch
@[expose] public section

/-! ## Composition, restriction and case splits -/
namespace ElevenPilot.Clearing
open Real Twelve Short
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

def Reduces (B C : Domain) : Prop := ∀ ⦃F : Sites⦄, Input F → Located B F → Located C F

variable {B C D : Domain} {P : Atlas} {A : Discounts} {L U : List Move}

theorem Reduces.trans (a : Reduces B C) (b : Reduces C D) : Reduces B D :=
  fun _ h p => b h (a h p)

theorem Reduces.basic (h : insideDomain B C=true) : Reduces B C :=
  fun _ _ p => inside_sound h p

theorem Reduces.empty (h : vacuous B=true) : Reduces B C :=
  fun _ _ p => (vacuous_sound h p).elim

def immediate (B C : Domain) := eachSite fun i => quick i (B i) (C i)

theorem Reduces.fast (h : immediate B C=true) : Reduces B C :=
  fun _ r p i => quick_sound r.outer i _ _ (p i) (eachSite_sound h i)

theorem runMoves_add (a : runMoves P A L=true) (b : runMoves P A U=true) :
    runMoves P A (L++U)=true := by
  simpa only [runMoves,List.all_append,Bool.and_eq_true] using And.intro a b

theorem Reduces.chart (e : atlasCheck P=true) (f : runMoves P A L=true)
    (g : insideDomain (resultOf P L) C=true) : Reduces (domainOf P) C :=
  fun _ h p => inside_sound g (result_sound h e f p)

theorem Reduces.discard (e : atlasCheck P=true) (f : runMoves P A L=true)
    (g : vacuous (resultOf P L)=true) : Reduces (domainOf P) C :=
  fun _ h p => (vacuous_sound g (result_sound h e f p)).elim

def replaceSite (B : Domain) (i : Index) (b : Bin) : Domain :=
  fun k => if k=i then b else B k

def halves (a : Bin) (j : ℕ) (m : ℤ) : Bin × Bin :=
  match j with
  | 0 => ({a with X := min a.X m}, {a with x := max a.x m})
  | 1 => ({a with Y := min a.Y m}, {a with y := max a.y m})
  | _ => ({a with T := min a.T m}, {a with t := max a.t m})

theorem bin_halves {q : Square} {z : ℝ} {b : Bin} (h : b.Contains q z) (j : ℕ) (m : ℤ) :
    (halves b j m).1.Contains q z ∨ (halves b j m).2.Contains q z := by
  unfold halves
  split
  · rcases le_total (localX q) (m:ℝ) with a|a
    · exact Or.inl ⟨h.x,h.y,h.t,by simpa using le_min h.X a,h.Y,h.T⟩
    exact Or.inr ⟨by simpa using max_le h.x a,h.y,h.t,h.X,h.Y,h.T⟩
  · rcases le_total (localY q) (m:ℝ) with a|a
    · exact Or.inl ⟨h.x,h.y,h.t,h.X,by simpa using le_min h.Y a,h.T⟩
    exact Or.inr ⟨h.x,by simpa using max_le h.y a,h.t,h.X,h.Y,h.T⟩
  · rcases le_total (rot q z) (m:ℝ) with a|a
    · exact Or.inl ⟨h.x,h.y,h.t,h.X,h.Y,by simpa using le_min h.T a⟩
    exact Or.inr ⟨h.x,h.y,by simpa using max_le h.t a,h.X,h.Y,h.T⟩

theorem replaced {F : Sites} {i : Index} {b : Bin} (p : Located B F)
    (h : b.Contains (F i) (origin F)) : Located (replaceSite B i b) F := by
  intro k
  unfold replaceSite
  split
  · next e => subst k; exact h
  exact p k

def leftHalf (B : Domain) (i : Index) (j : ℕ) (m : ℤ) :=
  replaceSite B i (halves (B i) j m).1
def rightHalf (B : Domain) (i : Index) (j : ℕ) (m : ℤ) :=
  replaceSite B i (halves (B i) j m).2

theorem Reduces.cut (i : Index) (j : ℕ) (m : ℤ)
    (a : Reduces (leftHalf B i j m) C) (b : Reduces (rightHalf B i j m) C) :
    Reduces B C := by
  intro F h p
  rcases bin_halves (p i) j m with c|c
  · exact a h (replaced p c)
  exact b h (replaced p c)

end
end ElevenPilot.Clearing
