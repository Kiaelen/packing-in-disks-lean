module

public import HitBridge
public import MeasureComplete

@[expose] public section
/-!
# A universal two-count inequality

Each disk packing pays a base cost for every square, a surcharge for its
inner squares and a further surcharge for its narrow squares. The budget
is a consequence of disjoint interiors, including in the presence of tangencies.
-/
namespace Twelve.TenMeasure
open AutoPilot Real Finset MeasureTheory
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000

def Inner (q : Square) : Prop := q.a^2 + q.b^2 < 1
def Narrow (q : Square) : Prop :=
  Inner q ∧ max |q.a| |q.b| < 80657/100000

def innerSet {n : ℕ} (Q : Fin n → Square) := univ.filter fun i => Inner (Q i)
def narrowSet {n : ℕ} (Q : Fin n → Square) := univ.filter fun i => Narrow (Q i)

def score (q : Square) : ℝ := weightedMeasure (canonical q).a (canonical q).b

theorem weight_total :
    ∑ j ∈ range 11, (weightNum j : ℝ) = 999999 := by
  norm_num [sum_range_succ,weightNum]

theorem score_eq (q : Square) :
    score q = ∑ j ∈ range 11, (weightNum j : ℝ) *
      angular q ((radiusNum j : ℝ) / 1000) := by
  unfold score weightedMeasure
  apply sum_congr rfl
  intro j hj
  have hrad : 0 < radiusNum j := by
    have hh : ∀ i : Fin 11, 0 < radiusNum i.val := by decide +kernel
    exact hh ⟨j,mem_range.mp hj⟩
  have hr : 0 < (radiusNum j : ℝ) / 1000 := by positivity
  unfold hitSet
  rw [angular_closed _ _ hr, angular_canonical q hr]
  rfl

theorem packing_budget {n : ℕ} {Q : Fin n → Square} {s : ℝ} (p : Packing Q s) :
    ∑ i, score (Q i) ≤ 999999 * (2*π) := by
  simp_rw [score_eq]
  rw [sum_comm, ← weight_total, sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (angular_cap p _) (by positivity)

theorem domain_of_far (q : Square) (hw : q.far ≤ 9/2) (k : ℕ)
    (hi : k < 2 → Inner q) (hn : k = 0 → Narrow q) :
    RealDomain k (canonical q).a (canonical q).b := by
  have h1 : k < 2 → |q.a|^2 + |q.b|^2 ≤ 1 := by
    intro h; rw [sq_abs,sq_abs]; exact (hi h).le
  have h2 : k = 0 → 100000 * max |q.a| |q.b| ≤ 80657 := by
    intro h; linarith [(hn h).2]
  refine ⟨le_min (abs_nonneg _) (abs_nonneg _), min_le_max, ?_, ?_, h2⟩
  · unfold Square.far at hw
    rcases le_total |q.a| |q.b| with h|h
    · simp only [canonical, max_eq_right h, min_eq_left h]; linarith
    · simp only [canonical, max_eq_left h, min_eq_right h]; linarith
  · intro hh
    rcases le_total |q.a| |q.b| with h|h
    · simp only [canonical, max_eq_right h, min_eq_left h]; linarith [h1 hh]
    · simp only [canonical, max_eq_left h, min_eq_right h]; exact h1 hh

theorem score_bound (q : Square) (hw : q.far ≤ 9/2) :
    ((67000:ℝ) + (if Inner q then 66300 else 0) + (if Narrow q then 21600 else 0)) *
      (2*π) ≤ score q := by
  unfold score
  by_cases a : Narrow q
  · rw [ite_eq_left a, ite_eq_left a.1]
    have h := AutoPilot.Complete.narrow_measure_bound _ _
      (domain_of_far q hw 0 (fun _ => a.1) (fun _ => a))
    norm_num [boundNum] at h ⊢
    exact h
  rw [ite_eq_right a]
  by_cases b : Inner q
  · rw [ite_eq_left b]
    have h := AutoPilot.Inner.inner_measure_bound _ _
      (domain_of_far q hw 1 (fun _ => b) (by omega))
    norm_num [boundNum] at h ⊢
    exact h
  rw [ite_eq_right b]
  have h := AutoPilot.Any.any_measure_bound _ _
    (domain_of_far q hw 2 (by omega) (by omega))
  norm_num [boundNum] at h ⊢
  exact h

theorem count_bound {n : ℕ} {Q : Fin n → Square} (p : Packing Q (9/2)) :
    67000*n + 66300*(innerSet Q).card + 21600*(narrowSet Q).card ≤ 999999 := by
  have h := (sum_le_sum (s := univ) fun i _ =>
    score_bound (Q i) ((containment _ _).mp (p.1 i))).trans (packing_budget p)
  rw [← sum_mul] at h
  have e := (mul_le_mul_iff_left₀ (by positivity : 0 < 2*π)).mp h
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter] at e
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at e
  unfold innerSet narrowSet

  rw [mul_comm (n:ℝ), mul_comm _ (66300:ℝ), mul_comm _ (21600:ℝ)] at e
  exact_mod_cast e

theorem three_force_exactly_three {Q : Fin 10 → Square} (p : Packing Q (9/2))
    (h : 3 ≤ (narrowSet Q).card) :
    (innerSet Q).card = 3 ∧ innerSet Q = narrowSet Q := by
  have hs : narrowSet Q ⊆ innerSet Q := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.1⟩
  have hn := card_le_card hs
  have he := count_bound p
  exact ⟨by omega, (eq_of_subset_of_card_le hs (by omega)).symm⟩

end
end Twelve.TenMeasure
