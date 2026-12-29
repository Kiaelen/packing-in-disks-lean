module
public import ClearingStep
public import ClearingInput
@[expose] public section

/-! ## A batch of independent bounds valid at the same incoming domain -/
namespace ElevenPilot.Clearing
open Real Twelve Short
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

def eachSite (f : Index → Bool) : Bool :=
  ((f 0 && f 1) && (f 2 && f 3)) && ((f 4 && f 5) && (f 6 && f 7))

theorem eachSite_sound {f : Index → Bool} (h : eachSite f=true) (i : Index) :
    f i=true := by
  simp only [eachSite,Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨a,b⟩,c,d⟩,⟨e,g⟩,j,m⟩
  fin_cases i <;> first | exact a | exact b | exact c | exact d | exact e | exact g | exact j | exact m

def Bin.wraps (u v : Bin) : Bool :=
  decide (u.x≤v.x ∧ u.y≤v.y ∧ u.t≤v.t ∧ v.X≤u.X ∧ v.Y≤u.Y ∧ v.T≤u.T)
def Bin.broken (u : Bin) : Bool :=
  decide (u.X<u.x ∨ u.Y<u.y ∨ u.T<u.t)

def insideDomain (A B : Domain) := eachSite (fun i => (B i).wraps (A i))
def vacuous (A : Domain) := !(eachSite fun i => !(A i).broken)
def domainOf (P : Atlas) : Domain := fun i => (P i).bin

theorem Bin.wrap_sound {a b : Bin} {q : Square} {z : ℝ}
    (h : a.wraps b=true) (p : b.Contains q z) : a.Contains q z := by
  obtain ⟨a,b,c,d,e,f⟩ := of_decide_eq_true h
  exact ⟨(Int.cast_le.mpr a).trans p.x,(Int.cast_le.mpr b).trans p.y,
    (Int.cast_le.mpr c).trans p.t,p.X.trans (Int.cast_le.mpr d),
    p.Y.trans (Int.cast_le.mpr e),p.T.trans (Int.cast_le.mpr f)⟩

variable {F : Sites} {B C : Domain} {P : Atlas} {A : Discounts}

theorem inside_sound (h : insideDomain B C=true) (p : Located B F) : Located C F :=
  fun i => Bin.wrap_sound (eachSite_sound h i) (p i)

theorem vacuous_sound (h : vacuous B=true) (p : Located B F) : False := by
  have b (i : Index) : (!(B i).broken) = true := by
    simp only [Bin.broken,Bool.not_eq_true',decide_eq_false_iff_not,not_or,not_lt]
    have c := p i
    exact ⟨Int.cast_le.mp (c.x.trans c.X),Int.cast_le.mp (c.y.trans c.Y),
      Int.cast_le.mp (c.t.trans c.T)⟩
  unfold vacuous eachSite at h
  simp [b] at h

def atlasCheck (P : Atlas) : Bool :=
  eachSite fun i => (P i).valid (radiusFloor i) (facets i)

theorem atlas_sound (h : Outside F) (v : Located (domainOf P) F) (ok : atlasCheck P=true) :
    Covered P F :=
  fun i => Panel.sound (h.ground i) (h.size i) (v i) (eachSite_sound ok i)

def runMoves (P : Atlas) (A : Discounts) (l : List Move) :=
  l.all (fun m => m.check P A)

def resultOf (P : Atlas) (l : List Move) := applyAll (domainOf P) l

theorem runMoves_sound (h : Input F) (p : Covered P F) (l : List Move)
    (ok : runMoves P A l=true) : Located (resultOf P l) F :=
  applyAll_sound h p l ok (fun i => (p i).bounds)

theorem result_sound (h : Input F) {l : List Move}
    (ok : atlasCheck P=true) (chk : runMoves P A l=true) (v : Located (domainOf P) F) :
    Located (resultOf P l) F :=
  runMoves_sound h (atlas_sound h.outer v ok) l chk

end
end ElevenPilot.Clearing
