module
public import ClearingStock
@[expose] public section
/-! ## Intersecting contractions obtained from a shared set of rows -/
namespace ElevenPilot.Clearing
open Real Twelve Short
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

structure Bound where
  site : Index
  side : Side
  m : ℤ
  amount : ℕ
  terms : List ℕ

def Bound.goal (b : Bound) := b.side.bound b.m b.site

def Bound.check (b : Bound) (S : Stock) (L : Code) :=
  b.terms.all (fun k => S.admitted L (k &&& 65535)) && decide (0<b.amount ∧
    ((S.combine L b.terms).plus (b.goal.times (-(b.amount:ℤ)))).maxAt S.mesh ≤ 0)

def Bound.apply (b : Bound) (A : Domain) : Domain :=
  fun i => if i=b.site then b.side.tighten b.m (A i) else A i

def refineBox (A : Domain) : List Bound → Domain
  | [] => A
  | b::l => refineBox (b.apply A) l

variable {S : Stock} {L : Code} {F : Sites} {b : Bound} {A B C : Domain} {M : List Bound}

theorem Bound.sound (h : Source F) (p : Covered S.mesh F)
    (ok : S.Valid=true) (laws : Licensed L) (e : b.check S L=true) (r : Located A F) :
    Located (b.apply A) F := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at e
  have y := (Stock.combine_sound h p ok laws e.1).reduce p e.2.1 e.2.2
  rw [goal,Side.bound,Row.Holds,Row.item_value] at y
  intro i
  unfold apply
  split
  · next q => subst i; exact b.side.tighten_sound (r b.site) y
  exact r i

theorem refineBox_sound (h : Source F) (p : Covered S.mesh F)
    (ok : S.Valid=true) (laws : Licensed L) (e : M.all (fun b => b.check S L)=true)
    (r : Located A F) : Located (refineBox A M) F := by
  induction M generalizing A with
  | nil => exact r
  | cons b l ih =>
    rw [List.all_cons,Bool.and_eq_true] at e
    exact ih e.2 (Bound.sound h p ok laws e.1 r)

def Shrinks (B C : Domain) : Prop :=
  ∀ ⦃F : Sites⦄, Source F → Located B F → Located C F

theorem Reduces.strengthen (a : Reduces A B) : Shrinks A B := fun _ h => a h.toInput

theorem Shrinks.trans (a : Shrinks A B) (b : Shrinks B C) : Shrinks A C :=
  fun _ h p => b h (a h p)

theorem Shrinks.basic (e : insideDomain A B=true) : Shrinks A B :=
  (Reduces.basic e).strengthen

theorem Shrinks.fast (e : immediate A B=true) : Shrinks A B :=
  (Reduces.fast e).strengthen

theorem Shrinks.cut (i : Index) (j : ℕ) (m : ℤ)
    (a : Shrinks (leftHalf A i j m) C) (b : Shrinks (rightHalf A i j m) C) :
    Shrinks A C := by
  intro F h p
  rcases bin_halves (p i) j m with r|r
  · exact a h (replaced p r)
  exact b h (replaced p r)

def Stock.result (S : Stock) (M : List Bound) := refineBox (domainOf S.mesh) M

theorem Shrinks.frame (S : Stock) (L : Code) (M : List Bound)
    (e : immediate A (domainOf S.mesh)=true)
    (u : atlasCheck S.mesh=true) (ok : S.Valid=true) (laws : Licensed L)
    (eq : M.all (fun b => b.check S L)=true) :
    Shrinks A (S.result M) := by
  intro F h p
  have r := Shrinks.fast e h p
  exact refineBox_sound h (atlas_sound h.outer r u) ok laws eq r

theorem Shrinks.empty (e : vacuous A=true) : Shrinks A B := (Reduces.empty e).strengthen

theorem Stock.checked_add (P : Atlas) {U V : List ℕ}
    (h : U.all (fun k => (ticket k).accept P)=true)
    (f : V.all (fun k => (ticket k).accept P)=true) :
    (U++V).all (fun k => (ticket k).accept P)=true := by
  rw [List.all_append,h,f];rfl

end
end ElevenPilot.Clearing
