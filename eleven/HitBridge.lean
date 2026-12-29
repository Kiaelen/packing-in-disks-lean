module

public import DiskTwelveCore
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

@[expose] public section
namespace Twelve
open Set MeasureTheory Real Filter
noncomputable section

private theorem level_countable (f : ℝ → ℝ) (g h : ℤ → ℝ → ℝ)
    (hf : ∀ x y, f x = f y → ∃ k, y = g k x ∨ y = h k x) (z : ℝ) :
    {t | f t = z}.Countable := by
  by_cases ex : ∃ t, f t = z
  · obtain ⟨x,rfl⟩ := ex
    refine ((countable_range (fun k => g k x)).union (countable_range (fun k => h k x))).mono ?_
    intro y hy
    obtain ⟨k, hk | hk⟩ := hf x y (Eq.symm hy)
    · exact Or.inl ⟨k, hk.symm⟩
    · exact Or.inr ⟨k, hk.symm⟩
  · rw [show {t | f t = z} = ∅ by ext t; simp [not_exists.mp ex t]]
    exact countable_empty

private theorem ae_off (f : ℝ → ℝ) (hf : ∀ z, {t | f t = z}.Countable)
    (x : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ t ∂volume, |r * f t - x| ≠ 1/2 := by
  apply ae_iff.mpr
  apply Set.Countable.measure_zero
  refine ((hf ((x+1/2)/r)).union (hf ((x-1/2)/r))).mono ?_
  intro t ht
  have hh : |r * f t - x| = 1/2 := not_not.mp ht
  change f t = _ ∨ f t = _
  rcases le_total 0 (r * f t - x) with h|h
  · rw [abs_of_nonneg h] at hh
    left; apply (eq_div_iff hr.ne').mpr; linarith
  · rw [abs_of_nonpos h] at hh
    right; apply (eq_div_iff hr.ne').mpr; linarith

/-- A circle cuts the four supporting lines in a null set of angles.
Consequently the measure of closed hits is the interior angular integral. -/
theorem angular_closed (x y : ℝ) {r : ℝ} (hr : 0 < r) :
    (volume {t ∈ Ico 0 (2 * Real.pi) | |r * Real.cos t - x| ≤ 1/2 ∧
      |r * Real.sin t - y| ≤ 1/2}).toReal = angular ⟨x,y,0⟩ r := by
  have hcos := ae_off cos (level_countable cos (fun k a => 2*k*π+a)
    (fun k a => 2*k*π-a) (fun _ _ h => cos_eq_cos_iff.mp h)) x hr
  have hsin := ae_off sin (level_countable sin (fun k a => 2*k*π+a)
    (fun k a => (2*k+1)*π-a) (fun _ _ h => sin_eq_sin_iff.mp h)) y hr
  let T : Set ℝ := {t | (Square.mk x y 0).inside (ray r t)}
  have mT : MeasurableSet T := by
    simp only [T, Square.inside, frame, ray, Real.cos_zero, Real.sin_zero, mul_one,
      mul_zero, add_zero, sub_zero, ofPred_and]
    exact (measurableSet_lt (by fun_prop) measurable_const).inter
      (measurableSet_lt (by fun_prop) measurable_const)
  have he : {t ∈ Ico 0 (2 * Real.pi) | |r * Real.cos t - x| ≤ 1/2 ∧
      |r * Real.sin t - y| ≤ 1/2} =ᵐ[volume] (Ioc 0 (2*π) ∩ T) := by
    filter_upwards [hcos, hsin, (Ico_ae_eq_Ioc : Ico (0:ℝ) (2*π) =ᵐ[volume] Ioc 0 (2*π))] with t a b h
    have hh : t ∈ Ico (0:ℝ) (2*π) ↔ t ∈ Ioc (0:ℝ) (2*π) := h
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, hh, T,
      Square.inside, frame, ray, cos_zero, sin_zero, mul_one, mul_zero, add_zero, sub_zero,
      le_iff_lt_or_eq, a, b, or_false]
  rw [measure_congr he, angular, intervalIntegral.integral_of_le (by positivity),
    onRay, setIntegral_indicator mT, setIntegral_const]
  simp [Measure.real, T]

end
end Twelve
