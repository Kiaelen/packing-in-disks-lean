module
public import QSlider
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section
/-!
# The physical squares up to an orthogonal transformation and relabelling

Only the points of the tiles are compared. Changing the choice of
frame for a single tile by a quarter turn has no effect on the orbit.
-/
namespace ElevenRoot
open Real SquareGrid Quadratic
noncomputable section

def flipPoint (b : Bool) (z : Point) : Point := if b then (z.1,-z.2) else z

def place (α : ℝ) (b : Bool) (z : Point) : Point :=
  flipPoint b (cos α*z.1 - sin α*z.2, sin α*z.1 + cos α*z.2)

def Congruent (f g : Fin 11 → Pose) : Prop :=
  ∃ α : ℝ, ∃ b : Bool, ∃ σ : Equiv.Perm (Fin 11),
  ∀ i z, inside (f (σ i)) 1 (place α b z) ↔ inside (g i) 1 z

def InFamily (t : Vec 26) (f : Fin 11 → Pose) : Prop :=
  (∀ i, valid (f i)) ∧ ∃ h, bottom t ≤ h ∧ h ≤ top t ∧ Congruent f (layout t h)

end
end ElevenRoot
