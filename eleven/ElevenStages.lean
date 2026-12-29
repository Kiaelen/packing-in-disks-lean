module
public import ElevenAssembly
public import ElevenThree
public import SeamResult
@[expose] public section

namespace ElevenPilot
open Twelve Real SquareGrid Quadratic ElevenRoot
noncomputable section
theorem three_inner_bound : ThreeBound := by
  intro Q s hp hs
  exact (exactly_three hp (hs.trans (by norm_num [SearchCap]))).1

theorem reduced_assembly (h224 : Reject224) (h233 : Reduce233)
    {x : Vec 26} (he : Enclosed x) (hc : Contacts x) :
    IsLeast {r : ℝ | UnitFeasible 11 r} (x 25) ∧
    ∀ f : Fin 11 → Pose, SquareGrid.Packing f 1 (x 25) ↔ InFamily x f :=
  ⟨complete_min three_inner_bound h224 h233 he hc,
    complete_class three_inner_bound h224 h233 he hc⟩

end
end ElevenPilot
