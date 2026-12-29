module
public import ClearingColdTree
@[expose] public section

/-! ## Splitting large trees into independently checked blocks -/
namespace ElevenPilot.Clearing.Cold
open Short Twelve
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {A B C : Domain} {F : Sites} {L : Code}


inductive Block where
  | solved (t : Tree)
  | link (B : Domain)
  | fork (B : Domain) (i : Index) (j : ℕ) (k : ℤ) (a b : Block)
  | tighten (s : Stock) (bounds : List Bound) (B : Domain) (a : Block)

def Block.links (C : Domain) : Block → Prop
  | .solved _ => True
  | .link B => Shrinks B C
  | .fork _ _ _ _ a b => links C a ∧ links C b
  | .tighten _ _ _ a => links C a

def Block.check (L : Code) (A : Domain) : Block → Bool
  | .solved t => t.check L A
  | .link B => insideDomain A B
  | .fork B i j k a b => insideDomain (bump A) B &&
      check L (leftHalf B i j k) a && check L (rightHalf B i j k) b
  | .tighten s bounds B a => insideDomain (bump A) (domainOf s.mesh) &&
      atlasCheck s.mesh && s.Valid && bounds.all (fun b => b.check s L) &&
      insideDomain (s.result bounds) B && check L B a


theorem Block.excludes {t : Block} (laws : Licensed L) (ok : t.check L A=true)
    (ends : t.links C) : Shrinks A C := by
  induction t generalizing A with
  | solved t =>
    rw [check] at ok
    exact Tree.excludes laws ok
  | link B =>
    rw [check] at ok
    rw [links] at ends
    exact (Shrinks.basic ok).trans ends
  | fork B i j k a b ha hb =>
    simp only [check,Bool.and_eq_true] at ok
    exact (advance ok.1.1).trans (Shrinks.cut i j k (ha ok.1.2 ends.1) (hb ok.2 ends.2))

-- Local contraction step.
  | tighten s bounds B a ha =>
    simp only [check,Bool.and_eq_true] at ok
    intro F h p
    have r := advance ok.1.1.1.1.1 h p
    have g := atlas_sound h.outer r ok.1.1.1.1.2
    have m := refineBox_sound h g ok.1.1.1.2 laws ok.1.1.2 r
    exact ha ok.2 ends h (inside_sound ok.1.2 m)

end
end ElevenPilot.Clearing.Cold
