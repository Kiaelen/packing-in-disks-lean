module
public import ClearingCentre
public import ClearingStretch
public import ClearingFocus
@[expose] public section

/-! # Shared linear cuts

An angular bound is verified once on its original box. Different
nonnegative rational combinations of the checked inequalities can
then restrict any number of coordinates on that box. The only input
allowed from a different box is a row proved on a containing box.
-/
namespace ElevenPilot.Clearing
open Real Twelve Short
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

structure Source (F : Sites) : Prop extends Input F where
  middle : Intermediate F → Low F (8/5)
  carrier : ∃ q, Carrier q F
  focused : Focused F

structure Law where
  box : Domain
  row : Row

def Law.Valid (v : Law) := ∀ ⦃F : Sites⦄, Source F → Located v.box F → v.row.Holds F
abbrev Code := List Law
def Licensed (L : Code) := ∀ v ∈ L, Law.Valid v

theorem Licensed.base : Licensed [] := by simp [Licensed]

theorem Licensed.cons {v : Law} {L : Code} (a : v.Valid) (b : Licensed L) :
    Licensed (v::L) := by
  intro w r
  rcases List.mem_cons.mp r with rfl|h
  · exact a
  exact b w h

structure Stock where
  mesh : Atlas
  rates : Discounts
  words : List ℕ

namespace Stock
variable {S : Stock} {L : Code} {F : Sites}

def Valid (s : Stock) : Bool := s.words.all fun k => (ticket k).accept s.mesh

def lookup (s : Stock) (n : ℕ) : Row :=
  match s.words[n]? with
  | none => .zero
  | some k => (ticket k).row

theorem lookup_sound (h : Source F) (p : Covered S.mesh F)
    (ok : S.Valid=true) (n : ℕ) : (S.lookup n).Holds F := by
  unfold lookup
  split
  · simp [Row.Holds]
  · next k he =>
    exact Ticket.sound _ h.outer p (List.all_eq_true.mp ok k (List.mem_of_getElem? he))

def read (s : Stock) (L : Code) (n : ℕ) : Row :=
  if n<21 then globalRow s.rates n
  else if n=21 then middleRow
  else if n<2048 then
    match L[n-32]? with
    | some v => v.row
    | none => .zero
  else s.lookup (n-2048)

def admitted (s : Stock) (L : Code) (n : ℕ) : Bool :=
  let A := domainOf s.mesh
  if n<21 then globalCheck s.rates A n
  else if n=21 then middleEnough A
  else if n<2048 then
    match L[n-32]? with
    | some v => insideDomain A v.box
    | none => true
  else true

theorem read_sound (h : Source F) (p : Covered S.mesh F)
    (ok : S.Valid=true) (laws : Licensed L) {n : ℕ}
    (e : S.admitted L n=true) : (S.read L n).Holds F := by
  have r : Located (domainOf S.mesh) F := fun i => (p i).bounds
  unfold read
  by_cases h₀ : n<21
  · rw [ite_eq_left h₀]
    exact global_sound h.toInput r _ _ (by simpa only [admitted,ite_eq_left h₀] using e)
  rw [ite_eq_right h₀]
  by_cases h₁ : n=21
  · rw [ite_eq_left h₁]
    exact middle_holds h.middle r (by simpa only [admitted,ite_eq_right h₀,ite_eq_left h₁] using e)
  rw [ite_eq_right h₁]
  by_cases h₂ : n<2048
  · rw [ite_eq_left h₂]
    split
    · next v hv =>
      have h₃ : insideDomain (domainOf S.mesh) v.box=true := by
        simpa only [admitted,ite_eq_right h₀,ite_eq_right h₁,ite_eq_left h₂,hv] using e
      exact laws v (List.mem_of_getElem? hv) h (inside_sound h₃ r)
    · simp [Row.Holds]
  rw [ite_eq_right h₂]
  exact lookup_sound h p ok _

def combine (S : Stock) (L : Code) : List ℕ → Row
  | [] => .zero
  | a::l => ((S.read L (a &&& 65535)).times (a >>> 16)).plus (S.combine L l)

theorem combine_sound (h : Source F) (p : Covered S.mesh F)
    (ok : S.Valid=true) (laws : Licensed L) {l : List ℕ}
    (e : l.all (fun k => S.admitted L (k &&& 65535))=true) :
    (S.combine L l).Holds F := by
  induction l with
  | nil => simp [combine,Row.Holds]
  | cons a l ih =>
    rw [List.all_cons,Bool.and_eq_true] at e
    exact ((read_sound h p ok laws e.1).times (Int.natCast_nonneg _)).plus (ih e.2)

end Stock

end
end ElevenPilot.Clearing
