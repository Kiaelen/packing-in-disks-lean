module
public import RadialGeometry
public import RadialAny
public import RadialInner
public import RadialLarge
public import RadialOuter
public import RadialOuterStrong

@[expose] public section
/-!
# Radial reduction for eleven freely rotated unit squares

The five lower bounds and three numerical budgets use the exact constants
of the manuscript. The certificates have fresh adaptive boxes, direct
sine/cosine tests and kernel-checked integer inequalities.
-/
namespace ElevenPilot
open Twelve Real
noncomputable section

theorem outer_bound {q : Square} (hw : q.far ≤ (1107/500)^2) (hq : ¬Inner q) :
    1111300000 ≤ charge schone q := by
  have hx := coarse (show q.far ≤ 5 by linarith)
  have hn := xmax_nonneg q
  have hd : 1 ≤ d2 q := le_of_not_gt hq
  have h := useRule (k := kOuter) Outer.proved (q := q) (by norm_num [kOuter]; linarith)
    hx.1 (by norm_num [kOuter]; linarith) (by norm_num [kOuter]; linarith [hx.2])
    (by norm_num [kOuter]; linarith) (by norm_num [kOuter]; linarith [hx.1])
  norm_num [kOuter] at h
  exact h

theorem inner_bound {q : Square} (hw : q.far ≤ (1107/500)^2) (hq : Inner q) :
    143856000 ≤ charge schtwo q := by
  have hx := coarse (show q.far ≤ 5 by linarith)
  have hn := xmax_nonneg q
  have hd : d2 q < 1 := hq
  have h := useRule (k := kInner) Inner.proved (q := q) (by norm_num [kInner]; linarith)
    hx.1 (by norm_num [kInner]; linarith [d2_nonneg q]) (by norm_num [kInner]; linarith)
    (by norm_num [kInner]; linarith) (by norm_num [kInner]; linarith [hx.1])
  norm_num [kInner] at h
  exact h

theorem any_bound {q : Square} (hw : q.far ≤ (1107/500)^2) :
    47952000 ≤ charge schtwo q := by
  have hx := coarse (show q.far ≤ 5 by linarith)
  have hn := xmax_nonneg q
  have h := useRule (k := kAny) Any.proved (q := q) (by norm_num [kAny]; linarith)
    hx.1 (by norm_num [kAny]; linarith [d2_nonneg q]) (by norm_num [kAny]; linarith [hx.2])
    (by norm_num [kAny]; linarith) (by norm_num [kAny]; linarith [hx.1])
  norm_num [kAny] at h
  exact h

theorem outer_strong {q : Square} (hw : q.far ≤ (1107/500)^2) (hq : ¬Inner q) :
    110400000 ≤ charge schthree q := by
  have hx := coarse (show q.far ≤ 5 by linarith)
  have hn := xmax_nonneg q
  have hd : 1 ≤ d2 q := le_of_not_gt hq
  have h := useRule (k := kOuterStrong) OuterStrong.proved (q := q)
    (by norm_num [kOuterStrong]; linarith)
    hx.1 (by norm_num [kOuterStrong]; linarith) (by norm_num [kOuterStrong]; linarith [hx.2])
    (by norm_num [kOuterStrong]; linarith) (by norm_num [kOuterStrong]; linarith [hx.1])
  norm_num [kOuterStrong] at h
  exact h

theorem large_bound {q : Square} (hw : q.far ≤ (1107/500)^2) (hq : Inner q)
    (hb : 21/25 ≤ xmax q) : 117000000 ≤ charge schthree q := by
  have hx := coarse (show q.far ≤ 5 by linarith)
  have hd : d2 q < 1 := hq
  have h := useRule (k := kLarge) Large.proved (q := q)
    (by norm_num [kLarge]; linarith)
    hx.1 (by norm_num [kLarge]; linarith [d2_nonneg q]) (by norm_num [kLarge]; linarith)
    (by norm_num [kLarge]; linarith) (by norm_num [kLarge]; linarith [hx.1])
  norm_num [kLarge] at h
  exact h

lemma total_one : total schone = 10000000000 := by decide +kernel
lemma total_two : total schtwo = 999000000 := by decide +kernel
lemma total_three : total schthree = 1000000000 := by decide +kernel

/-- In a disk of radius at most 2.214, any family of eleven unit squares
with disjoint interiors has three or four inner centers. With three inner
centers, both edge-frame coordinates of each have absolute value below 0.84. -/
theorem radial {Q : Fin 11 → Square} {s : ℝ} (p : Packing Q s) (hs : s ≤ (1107/500)^2) :
    (countIn Q = 3 ∨ countIn Q = 4) ∧
    (countIn Q = 3 → ∀ i, Inner (Q i) → xmax (Q i) < 21/25) := by
  classical
  have hw (i) := ((containment (Q i) s).mp (p.1 i)).trans hs
  have hl := by_count p schone (fun i _ => charge_nonneg _ (Q i))
    (fun i hi => outer_bound (hw i) hi)
  have hu := by_count p schtwo (fun i hi => inner_bound (hw i) hi)
    (fun i _ => any_bound (hw i))
  rw [total_one] at hl
  rw [total_two] at hu
  norm_num at hl hu
  constructor
  · have low : 2 < (countIn Q:ℝ) := by linarith only [hl]
    have high : (countIn Q:ℝ) < 5 := by linarith only [hu]
    have l : 2 < countIn Q := by exact_mod_cast low
    have h : countIn Q < 5 := by exact_mod_cast high
    omega
  intro hk i hi
  by_contra! hb
  let bonus (j : Fin 11) : ℝ := if i = j then 117000000 else 0
  have sb : ∑ j, bonus j = 117000000 := by simp [bonus]
  have comp : ∑ j, ((if Inner (Q j) then 0 else 110400000) + bonus j) ≤
      ∑ j, charge schthree (Q j) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases e : i = j
    · subst j
      simpa [bonus,hi] using large_bound (hw i) hi hb
    · by_cases h : Inner (Q j)
      · simpa [h,bonus,e] using charge_nonneg schthree (Q j)
      · simpa [h,bonus,e] using outer_strong (hw j) h
  have lim := comp.trans (budget p schthree)
  rw [Finset.sum_add_distrib,sb,total_three] at lim
  have rest : ∑ j, (if Inner (Q j) then (0:ℝ) else 110400000) =
      11 * 110400000 - (countIn Q:ℝ)*110400000 := by
    have eq (j) : (if Inner (Q j) then (0:ℝ) else 110400000) =
        110400000 - (if Inner (Q j) then 110400000 else 0) := by split <;> norm_num
    simp_rw [eq]
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    simp [countIn]
  rw [rest,hk] at lim
  norm_num at lim
end
end ElevenPilot
