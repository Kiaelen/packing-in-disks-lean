module
public import TenBridge
public import ThreeFinal

@[expose] public section
namespace TenDisk
open Real
noncomputable section

/-- The exact minimum is attained, and no smaller radius is feasible. -/
theorem minimum : IsLeast {R : ℝ | Feasible 10 R} (3/√2) :=
  is_min Twelve.Three.threeExcluded

/-- Exactly ten unit squares fit at the threshold radius. -/
theorem capacity : IsGreatest {n : ℕ | Feasible n (3/√2)} 10 :=
  cap

/-- Both directions of the classification, without a contact assumption. -/
theorem classification (c : Fin 10 → Pt) (θ : Fin 10 → ℝ) :
    Packing c θ (fun _i => 1) (3/√2) ↔ Family c θ 1 := by
  rw [at_radius,family_iff]
  exact ⟨Twelve.TenClass.classify_of_three Twelve.Three.threeExcluded,
    Twelve.TenClass.InFamily.pack⟩

/-- In the unit disk this is the largest possible shortest side,
even when the ten squares may have different side lengths. -/
theorem largest_minimum :
    IsGreatest {s : ℝ | ∃ c θ d, Packing (n:=10) c θ d 1 ∧ s = ⨅ i, d i} (√2/3) :=
  best_min Twelve.Three.threeExcluded

/-- Equality forces all side lengths and the entire scaled configuration. -/
theorem equality (c : Fin 10 → Pt) (θ d : Fin 10 → ℝ) :
    Packing c θ d 1 ∧ (⨅ i, d i) = √2/3 ↔
      (∀ i, d i = √2/3) ∧ Family c θ (√2/3) := by
  rw [varied,uniform_iff]
  exact Twelve.TenClass.mixed_rigidity Twelve.Three.threeExcluded

end
end TenDisk
