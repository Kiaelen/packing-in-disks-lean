module
public import ElevenMixSlide
@[expose] public section

/-!
## Equality at the optimal minimum side length

Coordinates are dilated about the disk center. The frames, labels, and
all orientations of the input poses are unchanged by this step.
-/
namespace ElevenRoot
open SquareGrid Quadratic
noncomputable section

theorem varied_extremal {t : Vec 26} (he : Enclosed t) (hc : Contacts t)
    (Hclass : ∀ g : Fin 11 → Pose, Packing g 1 (t 25) ↔ InFamily t g)
    (f : Fin 11 → Pose) (d : Fin 11 → ℝ) :
    (Varied f d 1 ∧ (⨅ i, d i) = 1/t 25) ↔
      (∀ i, d i = 1/t 25) ∧ InFamily t (dilate (t 25) ∘ f) := by
  have ht : 0 < t 25 := by linarith only [(radius_bounds he).1]
  constructor
  · rintro ⟨P,h⟩
    have hd (i : Fin 11) : 1 ≤ t 25 * d i := by
      have h₁ := ciInf_le (Set.finite_range d).bddBelow i
      rw [h] at h₁
      rw [mul_comm]
      exact (div_le_iff₀ ht).mp h₁
    have W := P.scale ht
    rw [mul_one] at W
    have hf := (Hclass _).mp (W.shrink hd)
    refine ⟨fun i => ?_,hf⟩
    rw [eq_div_iff ht.ne',mul_comm]
    exact hf.no_enlargement he hc W hd i
  · rintro ⟨heq,hf⟩
    rw [funext heq,ciInf_const]
    exact ⟨varied_restore ((Hclass _).mpr hf) ht,rfl⟩

end
end ElevenRoot
