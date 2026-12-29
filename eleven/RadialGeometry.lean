module
public import RadialCert
public import HitBridge

@[expose] public section
/-!
# From one-square tests to weighted angular budgets for arbitrary packings

The center coordinates in the square's own frame can be folded into
0 ≤ y ≤ x by symmetry. Every rule applies to an actual square without
assumptions about the other squares. The budget uses disjoint interiors
and an almost-everywhere identification of the open and closed hit sets.
-/
namespace ElevenPilot
open Twelve Real
noncomputable section

def d2 (q : Square) : ℝ := q.a^2+q.b^2
def xmax (q : Square) : ℝ := max |q.a| |q.b|
def charge (z : Scheme) (q : Square) : ℝ :=
  weightedMeasure z (canonical q).a (canonical q).b / (2*π)
def total (z : Scheme) : ℕ := ∑ i ∈ Finset.range z.size, weightNum z i

lemma charge_nonneg (z : Scheme) (q : Square) : 0 ≤ charge z q := by
  unfold charge weightedMeasure
  exact div_nonneg (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg) (by positivity)

theorem budget {n : ℕ} {Q : Fin n → Square} {s : ℝ} (p : Packing Q s) (z : Scheme) :
    ∑ i, charge z (Q i) ≤ (total z : ℝ) := by
  unfold charge weightedMeasure
  rw [← Finset.sum_div, div_le_iff₀ (by positivity : 0 < 2*π), Finset.sum_comm]
  unfold total
  rw [Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  let r : ℝ := (radiusNum z j : ℝ) / 100000
  have hr : 0 < r := by unfold r radiusNum; positivity
  have he (q : Square) :
      (MeasureTheory.volume (hitSet r (canonical q).a (canonical q).b)).toReal =
      angular q r := by
    rw [angular_canonical q hr]
    exact angular_closed _ _ hr
  change ∑ i, (weightNum z j : ℝ) *
    (MeasureTheory.volume (hitSet r (canonical (Q i)).a (canonical (Q i)).b)).toReal ≤ _
  simp_rw [he]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (angular_cap p r) (Nat.cast_nonneg _)

def Valid (k : Rule) : Prop :=
  ∀ x y : ℝ, RealDomain k x y → (k.target : ℝ) * (2 * π) ≤ weightedMeasure k.sch x y

lemma d2_nonneg (q : Square) : 0 ≤ d2 q := by unfold d2; positivity
lemma xmax_nonneg (q : Square) : 0 ≤ xmax q := le_max_of_le_left (abs_nonneg _)

lemma canonical_data (q : Square) :
    0 ≤ (canonical q).b ∧ (canonical q).b ≤ (canonical q).a ∧
    (canonical q).a^2+(canonical q).b^2 = d2 q ∧
    (2*(canonical q).a+1)^2+(2*(canonical q).b+1)^2 = 4*q.far := by
  refine ⟨le_min (abs_nonneg _) (abs_nonneg _), min_le_max, ?_⟩
  unfold d2 Square.far
  rcases le_total |q.a| |q.b| with h|h
  · simp only [canonical, max_eq_right h, min_eq_left h, sq_abs]
    constructor <;> ring
  · simp only [canonical, max_eq_left h, min_eq_right h, sq_abs]
    exact ⟨trivial,by ring⟩

lemma coarse {q : Square} (hw : q.far ≤ 5) :
    xmax q ≤ 2 ∧ d2 q ≤ 8 := by
  obtain ⟨hy,hxy,hd,hf⟩ := canonical_data q
  have hx := hy.trans hxy
  have hx2 : (canonical q).a ≤ 2 := by nlinarith [sq_nonneg (2*(canonical q).b + 1)]
  exact ⟨hx2,by nlinarith⟩

theorem useRule {k : Rule} (cert : Valid k) {q : Square}
    (hwall : 1000000*q.far ≤ (k.wall : ℝ)) (h2 : xmax q ≤ 2)
    (hnear : (k.near : ℝ) ≤ 1000000*d2 q)
    (hfar : 1000000*d2 q ≤ (k.far : ℝ))
    (hleft : (k.left : ℝ) ≤ 100000*xmax q)
    (hright : 100000*xmax q ≤ (k.right : ℝ)) :
    (k.target : ℝ) ≤ charge k.sch q := by
  obtain ⟨hy,hxy,hd,hf⟩ := canonical_data q
  unfold charge
  rw [le_div_iff₀ (by positivity : 0 < 2*π)]
  apply cert
  refine ⟨hy,hxy,h2,?_,?_,?_,hleft,hright⟩
  · rw [hf]; linarith only [hwall]
  · rw [hd]; exact hnear
  · rw [hd]; exact hfar

def Inner (q : Square) : Prop := d2 q < 1
open scoped Classical
def countIn {n : ℕ} (Q : Fin n → Square) : ℕ :=
  (Finset.univ.filter fun i => Inner (Q i)).card

lemma sum_ge_by_count {n : ℕ} {Q : Fin n → Square} {A B : ℝ}
    (z : Scheme)
    (inside : ∀ i, Inner (Q i) → A ≤ charge z (Q i))
    (outside : ∀ i, ¬Inner (Q i) → B ≤ charge z (Q i)) :
    (countIn Q:ℝ) * A + ((n:ℝ) - countIn Q) * B ≤ ∑ i, charge z (Q i) := by
  classical
  have hb := Finset.sum_le_sum (s := Finset.univ)
    (f := fun i => (if Inner (Q i) then A-B else 0)+B)
    (g := fun i => charge z (Q i))
    (fun i _ => by
      by_cases h : Inner (Q i)
      · simpa [h] using inside i h
      · simpa [h] using outside i h)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at hb
  unfold countIn
  linarith only [hb]

theorem by_count {n : ℕ} {Q : Fin n → Square} {s A B : ℝ} (p : Packing Q s)
    (z : Scheme) (inside : ∀ i, Inner (Q i) → A ≤ charge z (Q i))
    (outside : ∀ i, ¬Inner (Q i) → B ≤ charge z (Q i)) :
    (countIn Q:ℝ) * A + ((n:ℝ) - countIn Q) * B ≤ (total z:ℝ) :=
  (sum_ge_by_count z inside outside).trans (budget p z)
end
end ElevenPilot
