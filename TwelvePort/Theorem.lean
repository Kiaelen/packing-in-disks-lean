module

public import TwelvePort.Core
public import TwelvePort.ProofA
public import TwelvePort.ProofC
public import TwelvePort.ProofE

@[expose] public section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

-- Twelve.lean
section
/-!
# Twelve freely oriented unit squares in a disk

No certificate hypothesis appears in the public theorems. The explicit
subdivision trees in ProofA, ProofC and ProofE inhabit inductive types. Only
their leaf comparisons require nontrivial closed arithmetic reductions.
-/
namespace Twelve
open Ang
noncomputable section

theorem first_verified : FirstTest :=
  first_of_cover (checked_sound nodeA_sound certifiedA)

theorem second_verified : CentralTest ∧ OuterTest :=
  testsB (core_of_cover (checked_sound nodeC_sound certifiedC))
    (edge_of_cover (checkedE_sound certifiedE))

def verifiedBounds : Bounds :=
  fromTests first_verified second_verified.1 second_verified.2 gap

/-- The minimum squared radius, using coordinates in each square's own frame. -/
theorem least_squared : IsLeast {s : ℝ | feasible s} 5 :=
  optimum_of_bounds verifiedBounds

/-- With arbitrary disk center and an independent world center and angle per
square, the minimum possible radius is exactly the positive square root of 5. -/
theorem least_radius (d : Point) :
    IsLeast {R : ℝ | ∃ c θ, WorldPacking d c θ R} (Real.sqrt 5) :=
  world_least verifiedBounds d

/-- All equality cases are the same cross up to one overall rotation and
a permutation. The assertion concerns sets, not the angles representing them. -/
theorem unique_packing {d : Point} {c : Fin 12 → Point} {θ : Fin 12 → ℝ}
    (p : WorldPacking d c θ (Real.sqrt 5)) :
    ∃ t : ℝ, ∃ σ : Equiv.Perm (Fin 12), ∀ i z,
      (worldClosed (c i) (θ i) z ↔ (cross (σ i)).closed (frame t (z-d))) ∧
      (worldInside (c i) (θ i) z ↔ (cross (σ i)).inside (frame t (z-d))) :=
  world_unique verifiedBounds p

/-- The closed disk of radius √5 fits at most twelve unit squares. -/
theorem exact_capacity :
    IsGreatest {n : ℕ | ∃ Q : Fin n → Square, Packing Q 5} 12 :=
  capacity verifiedBounds

end
end Twelve
end
