module
public import ClearingStripe
public import ClearingLanes
@[expose] public section

/-! ## A four-site case tree

Two checked affine outer-path projections make it possible to reason about
the four middle sites alone. Each closed leaf supplies its own covering
polygons and a strict separating linear combination. All other sites retain
their original polygons. A surviving leaf has to fit the central chart.
-/
namespace ElevenPilot.Clearing.Cases
open Real Twelve Short
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def tighten (A : Domain) : Domain :=
  narrowBin (fun i => Fast.contract i (A i))

def flat (A : Domain) : Domain := tighten (tighten A)

variable {A B C : Domain} {L : Code}

theorem sharpen (A : Domain) : Shrinks A (tighten A) :=
  fun _ h p => shrinkStripe h (fun i => Fast.contract_ok h.outer i (p i))

theorem flatten (A : Domain) : Shrinks A (flat A) :=
  (sharpen A).trans (sharpen _)

structure Clash where
  p : Panel
  q : Panel
  r : Panel
  u : Panel
  words : List ℕ
  coeffs : List ℕ

def Clash.mesh (d : Clash) : Atlas :=
  ![d.p,Strips.atlas 1,Strips.atlas 2,d.q,d.r,Strips.atlas 5,Strips.atlas 6,d.u]

def Clash.stock (d : Clash) : Stock := ⟨d.mesh,fun _ => ⟨0,0,0,0⟩,d.words⟩

def Clash.accept (d : Clash) (A : Domain) (L : Code) :=
  insideDomain A (domainOf d.mesh) && atlasCheck d.mesh && d.stock.Valid &&
    d.coeffs.all (fun k => d.stock.admitted L (k &&& 65535)) &&
    decide ((d.stock.combine L d.coeffs).maxAt d.mesh < 0)

theorem Clash.deny {d : Clash} (laws : Licensed L) (e : d.accept A L=true) :
    Shrinks A C := by
  intro F h p
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq] at e
  obtain ⟨⟨⟨⟨inside,valid⟩,ok⟩,use⟩,neg⟩ := e
  have r := atlas_sound h.outer (inside_sound inside p) valid
  have pos := Stock.combine_sound (S:=d.stock) (l:=d.coeffs) h r ok laws use
  have nonneg : (0:ℝ) ≤ ((d.stock.combine L d.coeffs).maxAt d.mesh:ℤ) :=
    le_trans pos (Row.upper _ r)
  have u : (0:ℤ) ≤ (d.stock.combine L d.coeffs).maxAt d.mesh := by exact_mod_cast nonneg
  exact (not_lt.mpr u neg).elim

inductive Tree where
  | easy
  | hit (d : Clash)
  | fork (i : Index) (j : ℕ) (m : ℤ) (left right : Tree)

def Tree.guarantees (L : Code) (A C : Domain) : Tree → Bool
  | .easy => vacuous (flat A) || insideDomain (flat A) C
  | .hit d => d.accept (flat A) L
  | .fork i j m u v =>
      u.guarantees L (leftHalf (flat A) i j m) C &&
      v.guarantees L (rightHalf (flat A) i j m) C

theorem tree (t : Tree) (laws : Licensed L) (ok : t.guarantees L A C=true) :
    Shrinks A C := by
  induction t generalizing A with
  | easy =>
    apply (flatten A).trans
    rw [Tree.guarantees,Bool.or_eq_true] at ok
    exact ok.elim Shrinks.empty Shrinks.basic
  | hit d =>
    exact (flatten A).trans (Clash.deny laws ok)
  | fork i j m u v hu hv =>
    rw [Tree.guarantees,Bool.and_eq_true] at ok
    exact (flatten A).trans (Shrinks.cut i j m (hu ok.1) (hv ok.2))

theorem glue (i : Index) (j : ℕ) (m : ℤ) {P Q : Domain}
    (u : Shrinks P C) (v : Shrinks Q C)
    (e : insideDomain (leftHalf (flat A) i j m) P=true)
    (f : insideDomain (rightHalf (flat A) i j m) Q=true) :
    Shrinks A C :=
  (flatten A).trans (Shrinks.cut i j m ((Shrinks.basic e).trans u) ((Shrinks.basic f).trans v))

end
end ElevenPilot.Clearing.Cases
