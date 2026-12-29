module
public import ClearingStripe
@[expose] public section

/-! ## Finite proof trees for simultaneous angular constraints

A terminal certificate consists of checked separation inequalities,
a nonnegative combination and a strictly negative maximum on a
product of polygonal panels. Interior nodes may tighten the current
domain and bisect any one coordinate. Every outer-node row still
requires a containing certified domain.
-/
namespace ElevenPilot.Clearing.Cold
open Short Twelve
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {A B C : Domain} {F : Sites} {L : Code}

def bump (A : Domain) := narrowBin (fun i => Fast.contract i (A i))

theorem step (A : Domain) : Shrinks A (bump A) := by
  intro F h p
  exact shrinkStripe h (fun i => Fast.contract_ok h.outer i (p i))

theorem advance (e : insideDomain (bump A) B=true) : Shrinks A B :=
  (step A).trans (Shrinks.basic e)

structure Stop where
  stock : Stock
  mix : List ℕ

def Stop.valid (s : Stop) (L : Code) : Bool :=
  atlasCheck s.stock.mesh && s.stock.Valid &&
  s.mix.all (fun k => s.stock.admitted L (k &&& 65535)) &&
  decide ((s.stock.combine L s.mix).maxAt s.stock.mesh < 0)

theorem Stop.impossible {s : Stop} (laws : Licensed L) (ok : s.valid L=true) :
    Shrinks (domainOf s.stock.mesh) C := by
  intro F h p
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  have w := atlas_sound h.outer p ok.1.1.1
  have b := Stock.combine_sound h w ok.1.1.2 laws ok.1.2
  have r := (s.stock.combine L s.mix).upper w
  exact False.elim (not_lt.mpr (le_trans b r) (Int.cast_lt_zero.mpr ok.2))

inductive Tree where
  | terminal (s : Stop)
  | reject
  | fork (B : Domain) (i : Index) (j : ℕ) (k : ℤ) (a b : Tree)
  | tighten (s : Stock) (bounds : List Bound) (B : Domain) (a : Tree)

def Tree.check (L : Code) (A : Domain) : Tree → Bool
  | .terminal s => insideDomain (bump A) (domainOf s.stock.mesh) && s.valid L
  | .reject => vacuous (bump A)
  | .fork B i j k a b => insideDomain (bump A) B &&
      check L (leftHalf B i j k) a && check L (rightHalf B i j k) b
  | .tighten s bounds B a => insideDomain (bump A) (domainOf s.mesh) &&
      atlasCheck s.mesh && s.Valid && bounds.all (fun b => b.check s L) &&
      insideDomain (s.result bounds) B && check L B a

theorem Tree.excludes {t : Tree} (laws : Licensed L) (ok : t.check L A=true) : Shrinks A C := by
  induction t generalizing A with
  | terminal s =>
    rw [check,Bool.and_eq_true] at ok
    exact (advance ok.1).trans (Stop.impossible laws ok.2)
  | reject =>
    rw [check] at ok
    exact (step A).trans (Shrinks.empty ok)
  | fork B i j k a b ha hb =>
    simp only [check,Bool.and_eq_true] at ok
    exact (advance ok.1.1).trans (Shrinks.cut i j k (ha ok.1.2) (hb ok.2))

-- Local contraction step.
  | tighten s bounds B a ha =>
    simp only [check,Bool.and_eq_true] at ok
    intro F h p
    have r := advance ok.1.1.1.1.1 h p
    have g := atlas_sound h.outer r ok.1.1.1.1.2
    have m := refineBox_sound h g ok.1.1.1.2 laws ok.1.1.2 r
    exact ha ok.2 h (inside_sound ok.1.2 m)

end
end ElevenPilot.Clearing.Cold
