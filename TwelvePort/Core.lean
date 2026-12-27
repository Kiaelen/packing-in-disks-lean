module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

public import Batteries.Data.Nat.Basic
public import TwelvePort.Arithmetic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

-- Geometric.lean
section
/-! ## Geometry -/
section
/- The geometric problem in Euclidean coordinates. Radius is squared. -/
namespace Twelve
noncomputable section
open Real

abbrev Point := ℝ × ℝ

/- The center in the square's rotated frame, and the frame's angle.
    All three parameters are arbitrary reals. -/
structure Square where
  a : ℝ
  b : ℝ
  θ : ℝ

def norm2 (p : Point) := p.1 ^ 2 + p.2 ^ 2

def frame (θ : ℝ) (p : Point) : Point :=
  (p.1 * cos θ + p.2 * sin θ, p.2 * cos θ - p.1 * sin θ)

theorem norm_frame (θ : ℝ) (p : Point) : norm2 (frame θ p) = norm2 p := by
  unfold norm2 frame
  dsimp
  linear_combination (p.1 ^ 2 + p.2 ^ 2) * Real.sin_sq_add_cos_sq θ

theorem frame_inv (θ : ℝ) (p : Point) : frame θ (frame (-θ) p) = p := by
  apply Prod.ext
  · simp only [frame, cos_neg, sin_neg]
    linear_combination p.1 * Real.sin_sq_add_cos_sq θ
  · simp only [frame, cos_neg, sin_neg]
    linear_combination p.2 * Real.sin_sq_add_cos_sq θ

def Square.closed (q : Square) (p : Point) : Prop :=
  |(frame q.θ p).1 - q.a| ≤ 1/2 ∧ |(frame q.θ p).2 - q.b| ≤ 1/2

def Square.inside (q : Square) (p : Point) : Prop :=
  |(frame q.θ p).1 - q.a| < 1/2 ∧ |(frame q.θ p).2 - q.b| < 1/2

def Square.far (q : Square) := (|q.a| + 1/2)^2 + (|q.b| + 1/2)^2

def Square.inner (q : Square) : Prop := q.a^2 + q.b^2 ≤ 1

def Packing {n : ℕ} (Q : Fin n → Square) (s : ℝ) : Prop :=
  (∀ i p, (Q i).closed p → norm2 p ≤ s) ∧
  ∀ i j, i ≠ j → ∀ p, (Q i).inside p → ¬ (Q j).inside p

def feasible (s : ℝ) : Prop := ∃ Q : Fin 12 → Square, Packing Q s

theorem bound_one (a x : ℝ) (h : |x - a| ≤ 1/2) :
    x^2 ≤ (|a| + 1/2)^2 := by
  have H : |x| ≤ |a| + 1/2 := by
    calc
      |x| = |x - a + a| := by rw [sub_add_cancel]
      _ ≤ |x - a| + |a| := abs_add_le _ _
      _ ≤ |a| + 1/2 := by linarith
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) H 2

def endpoint (a : ℝ) := if 0 ≤ a then a + 1/2 else a - 1/2

theorem endpoint_spec (a : ℝ) :
    |endpoint a - a| ≤ 1/2 ∧ (endpoint a)^2 = (|a| + 1/2)^2 := by
  unfold endpoint
  split
  · next h =>
      rw [abs_of_nonneg h]
      exact ⟨by rw [abs_le]; constructor <;> linarith, rfl⟩
  · next h =>
      rw [abs_of_neg (lt_of_not_ge h)]
      exact ⟨by rw [abs_le]; constructor <;> linarith, by ring⟩

theorem containment (q : Square) (s : ℝ) :
    (∀ p, q.closed p → norm2 p ≤ s) ↔ q.far ≤ s := by
  constructor
  · intro h
    let z : Point := (endpoint q.a, endpoint q.b)
    have hz : q.closed (frame (-q.θ) z) := by
      unfold Square.closed
      rw [frame_inv]
      exact ⟨(endpoint_spec q.a).1, (endpoint_spec q.b).1⟩
    have h' := h _ hz
    rw [norm_frame] at h'
    simpa only [z, norm2, (endpoint_spec q.a).2, (endpoint_spec q.b).2,
      Square.far] using h'
  · intro h p hp
    rw [← norm_frame q.θ p]
    exact le_trans (add_le_add (bound_one _ _ hp.1) (bound_one _ _ hp.2)) h

/- Doubled grid coordinates of the twelve centers. -/
def grid : Fin 12 → ℤ × ℤ :=
  ![(-3,-1), (-3,1), (-1,-3), (-1,-1), (-1,1), (-1,3),
    (1,-3), (1,-1), (1,1), (1,3), (3,-1), (3,1)]

def cross (i : Fin 12) : Square := ⟨(grid i).1 / (2:ℝ), (grid i).2 / (2:ℝ), 0⟩

theorem grid_sep : ∀ i j : Fin 12, i ≠ j →
    (grid i).1 + 2 ≤ (grid j).1 ∨ (grid j).1 + 2 ≤ (grid i).1 ∨
    (grid i).2 + 2 ≤ (grid j).2 ∨ (grid j).2 + 2 ≤ (grid i).2 := by
  decide +kernel

theorem grid_far : ∀ i : Fin 12,
    (|(grid i).1| + 1)^2 + (|(grid i).2| + 1)^2 ≤ 20 := by
  decide +kernel

theorem upper : Packing cross 5 := by
  constructor
  · intro i
    apply (containment _ _).2
    have h : (|((grid i).1 : ℝ)| + 1)^2 + (|((grid i).2 : ℝ)| + 1)^2 ≤ 20 := by
      exact_mod_cast grid_far i
    simp only [cross, Square.far, abs_div, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    linarith
  · intro i j hij p hi hj
    simp only [Square.inside, cross, abs_lt] at hi hj
    rcases grid_sep i j hij with h|h|h|h <;>
      have hh : (_ : ℝ) ≤ _ := Int.cast_le.mpr h <;> push_cast at hh <;> linarith

theorem feasible_five : feasible 5 := ⟨cross, upper⟩
end
end Twelve
end

/-! ## Angular -/
section
namespace Twelve
open Real MeasureTheory Set
open scoped Classical
noncomputable section

def ray (r t : ℝ) : Point := (r * cos t, r * sin t)

def onRay (q : Square) (r : ℝ) : ℝ → ℝ :=
  {t | q.inside (ray r t)}.indicator (fun _ => 1)

def angular (q : Square) (r : ℝ) := ∫ t in (0:ℝ)..2*π, onRay q r t

lemma onRay_int (q : Square) (r a b : ℝ) :
    IntervalIntegrable (onRay q r) volume a b := by
  have h : MeasurableSet {t | q.inside (ray r t)} := by
    apply IsOpen.measurableSet
    unfold Square.inside ray frame
    exact (isOpen_lt (f := fun t : ℝ => |r * cos t * cos q.θ + r * sin t * sin q.θ - q.a|)
      (by fun_prop) (continuous_const (y := (1:ℝ)/2))).inter
      (isOpen_lt (f := fun t : ℝ => |r * sin t * cos q.θ - r * cos t * sin q.θ - q.b|)
      (by fun_prop) (continuous_const (y := (1:ℝ)/2)))
  exact intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp
    (intervalIntegrable_const (μ := volume) (a := a) (b := b) (c := (1:ℝ)))).indicator h)

lemma onRay_cap {n : ℕ} {Q : Fin n → Square} {s : ℝ} (p : Packing Q s) (r t : ℝ) :
    ∑ i, onRay (Q i) r t ≤ 1 := by
  by_cases h : ∃ i, (Q i).inside (ray r t)
  · obtain ⟨i,hi⟩ := h
    rw [Finset.sum_eq_single i]
    · simp [onRay,hi]
    · intro j _ hji
      simp [onRay,p.2 i j hji.symm _ hi]
    · simp
  · push Not at h
    simp [onRay,h]

theorem angular_cap {n : ℕ} {Q : Fin n → Square} {s : ℝ} (p : Packing Q s) (r : ℝ) :
    ∑ i, angular (Q i) r ≤ 2*π := by
  have hint : ∀ i ∈ Finset.univ, IntervalIntegrable (onRay (Q i) r) volume 0 (2*π) :=
    fun i _ => onRay_int _ _ _ _
  have hs : IntervalIntegrable (fun t => ∑ i, onRay (Q i) r t) volume 0 (2*π) := by
    convert IntervalIntegrable.sum Finset.univ hint using 1
    ext t
    rw [Finset.sum_apply]
  unfold angular
  rw [← intervalIntegral.integral_finsetSum hint]
  simpa using intervalIntegral.integral_mono (by positivity : (0:ℝ) ≤ 2*π)
    hs (intervalIntegrable_const (c := (1:ℝ))) (fun t => onRay_cap p r t)

def flat (q : Square) : Square := ⟨q.a,q.b,0⟩

lemma frame_ray (θ r t : ℝ) : frame θ (ray r t) = ray r (t - θ) := by
  simp only [frame,ray,Real.cos_sub,Real.sin_sub]
  congr 1 <;> ring

lemma angular_flat (q : Square) (r : ℝ) : angular q r = angular (flat q) r := by
  have hp : Function.Periodic (onRay (flat q) r) (2*π) := by
    intro t
    have ee : ray r (t + 2*π) = ray r t := by simp [ray]
    by_cases hm : (flat q).inside (ray r t)
    · have hm' : (flat q).inside (ray r (t + 2*π)) := ee.symm ▸ hm
      simp [onRay,hm,hm']
    · have hm' : ¬(flat q).inside (ray r (t + 2*π)) := ee.symm ▸ hm
      simp [onRay,hm,hm']
  have h : onRay q r = fun t => onRay (flat q) r (t - q.θ) := by
    ext t
    simp [onRay, Set.indicator,Square.inside,flat,frame_ray]
  unfold angular
  rw [h,intervalIntegral.integral_comp_sub_right]
  convert hp.intervalIntegral_add_eq (0-q.θ) 0 using 1 <;> ring_nf
end
end Twelve
end

/-! ## Sector -/
section
namespace Twelve
open Real MeasureTheory Set
open scoped Classical
noncomputable section

def width (r a : ℝ) := max (arcsin (a/r)) 0

lemma width_mono {r : ℝ} (hr : 0 < r) : Monotone (width r) :=
  fun _ _ h => max_le_max_left_or_right h
  where
    max_le_max_left_or_right {a b : ℝ} (h : a ≤ b) : width r a ≤ width r b :=
      max_le_max (arcsin_le_arcsin (div_le_div_of_nonneg_right h hr.le)) le_rfl

lemma width_mem (r a : ℝ) : width r a ∈ Icc (0:ℝ) (π/2) :=
  ⟨le_max_right _ _, max_le (arcsin_le_pi_div_two _) pi_div_two_pos.le⟩

lemma width_lt {r t : ℝ} (hr : 0 < r) (ht : t ∈ Ioo 0 (π/2)) (a : ℝ) :
    width r a < t ↔ a < r * sin t := by
  rw [width, max_lt_iff, and_iff_left ht.1,
      arcsin_lt_iff_lt_sin' ⟨by linarith [ht.1, pi_pos],ht.2.le⟩, div_lt_iff₀ hr,mul_comm]

lemma lt_width {r t : ℝ} (hr : 0 < r) (ht : t ∈ Ioo 0 (π/2)) (a : ℝ) :
    t < width r a ↔ r * sin t < a := by
  rw [width,lt_max_iff,or_iff_left (not_lt.mpr ht.1.le),
      lt_arcsin_iff_sin_lt' ⟨by linarith [ht.1,pi_pos],ht.2⟩,lt_div_iff₀ hr,mul_comm]

def sector (r a b : ℝ) :=
  ∫ t in (0:ℝ)..π/2, onRay ⟨a,b,0⟩ r t

def lower (r a b : ℝ) := max (π/2 - width r (a+1/2)) (width r (b-1/2))
def upperEnd (r a b : ℝ) := min (π/2 - width r (a-1/2)) (width r (b+1/2))

lemma sector_test {r t : ℝ} (hr : 0 < r) (ht : t ∈ Ioo 0 (π/2)) (a b : ℝ) :
    (Square.mk a b 0).inside (ray r t) ↔
    t ∈ Ioo (lower r a b) (upperEnd r a b) := by
  have ht' : π/2 - t ∈ Ioo 0 (π/2) := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  simp only [Square.inside,frame,ray,cos_zero,sin_zero,mul_one,mul_zero,add_zero,sub_zero,abs_lt,mem_Ioo,lower,upperEnd,
    max_lt_iff, lt_min_iff]
  conv_rhs =>
    rw [sub_lt_comm, lt_sub_comm, lt_width hr ht',width_lt hr ht',
        lt_width hr ht,width_lt hr ht, sin_pi_div_two_sub]
  constructor
  · rintro ⟨⟨_,_⟩,⟨_,_⟩⟩
    constructor <;> constructor <;> linarith
  · rintro ⟨⟨_,_⟩,⟨_,_⟩⟩
    constructor <;> constructor <;> linarith

lemma sector_value {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    sector r a b = max (upperEnd r a b - lower r a b) 0 := by
  have ss : Ioo (lower r a b) (upperEnd r a b) ⊆ Ioo (0:ℝ) (π/2) :=
    Ioo_subset_Ioo ((width_mem _ _).1.trans (le_max_right _ _))
      ((min_le_right _ _).trans (width_mem _ _).2)
  rw [sector, intervalIntegral.integral_of_le pi_div_two_pos.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  calc
    _ = ∫ t in Ioo (0:ℝ) (π/2),
        (Ioo (lower r a b) (upperEnd r a b)).indicator (fun _ => (1:ℝ)) t := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      simp only [onRay,Set.indicator,mem_ofPred_eq,sector_test hr ht]
    _ = _ := by
      rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right ss,
        setIntegral_const, Real.volume_real_Ioo]
      simp
end
end Twelve
end

/-! ## Formula -/
section
namespace Twelve
open Real MeasureTheory Set
open scoped Classical
noncomputable section

lemma turn_quarter (a b r t : ℝ) :
    onRay ⟨a,b,0⟩ r (t+π/2) = onRay ⟨b,-a,0⟩ r t := by
  have he : |r * -sin t - a| = |r * sin t - -a| := by
    rw [show r * -sin t - a = -(r * sin t - -a) by ring,abs_neg]
  simp only [onRay,Set.indicator,Square.inside,mem_ofPred_eq,frame,ray,cos_zero,sin_zero,
    mul_zero,mul_one,sub_zero,add_zero,cos_add_pi_div_two,sin_add_pi_div_two,he,and_comm]

def window (r a b u v : ℝ) := ∫ t in u..v, onRay ⟨a,b,0⟩ r t

lemma turn_window (a b r u v : ℝ) :
    window r a b (u+π/2) (v+π/2) = window r b (-a) u v := by
  unfold window
  rw [← intervalIntegral.integral_comp_add_right]
  simp_rw [turn_quarter]

lemma window_join (r a b u v w : ℝ) :
    window r a b u w = window r a b u v + window r a b v w := by
  exact (intervalIntegral.integral_add_adjacent_intervals
    (onRay_int _ _ _ _) (onRay_int _ _ _ _)).symm

lemma quarters (q : Square) (r : ℝ) :
    angular q r = sector r q.a q.b + (sector r q.b (-q.a) +
      (sector r (-q.a) (-q.b) + sector r (-q.b) q.a)) := by
  rw [angular_flat]
  change window r q.a q.b 0 (2*π) = _
  rw [window_join _ _ _ 0 (π/2) _,show 2*π = 3*π/2 + π/2 by ring]
  have shift (a b v : ℝ) :
      window r a b (π/2) (v+π/2) = window r b (-a) 0 v := by
    simpa only [zero_add] using turn_window a b r 0 v
  rw [shift, window_join _ _ _ 0 (π/2) (3*π/2),show 3*π/2 = π + π/2 by ring,
      shift, window_join _ _ _ 0 (π/2) π]
  have last (a b : ℝ) : window r a b (π/2) π = window r b (-a) 0 (π/2) := by
    convert shift a b (π/2) using 1
    ring_nf
  rw [last,neg_neg]
  rfl

def cap (r a b : ℝ) := max (width r a + width r b - π/2) 0
def diff4 (K : ℝ → ℝ → ℝ) (a b : ℝ) :=
  K (a+1/2) (b+1/2) + K (a-1/2) (b-1/2) -
    K (a-1/2) (b+1/2) - K (a+1/2) (b-1/2)

lemma sector_cap {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    sector r a b = diff4 (cap r) a b := by
  rw [sector_value hr]
  unfold upperEnd lower diff4 cap
  have ha := width_mono hr (show a-1/2 ≤ a+1/2 by linarith)
  have hb := width_mono hr (show b-1/2 ≤ b+1/2 by linarith)
  generalize width r (a-1/2) = l at *
  generalize width r (a+1/2) = u at *
  generalize width r (b-1/2) = v at *
  generalize width r (b+1/2) = w at *
  grind only [min_def,max_def]
end
end Twelve
end

/-! ## Corners -/
section
namespace Twelve
open Real MeasureTheory Set
open scoped Classical
noncomputable section

def signedK (k : ℝ → ℝ → ℝ) (u v : ℝ) :=
  k u v - k (-u) v - k u (-v) + k (-u) (-v)

def quad (f : ℝ → ℝ → ℝ) (x y : ℝ) :=
  f x y + (f y (-x) + (f (-x) (-y) + f (-y) x))

lemma quad_diff (k : ℝ → ℝ → ℝ) (hs : ∀ x y, k x y = k y x) (x y : ℝ) :
    quad (diff4 k) x y = diff4 (signedK k) x y := by
  have n1 (u : ℝ) : -u+1/2 = -(u-1/2) := by ring
  have n2 (u : ℝ) : -u-1/2 = -(u+1/2) := by ring
  unfold quad diff4 signedK
  simp only [n1,n2]
  rw [hs (y+1/2) (-(x-1/2)), hs (y-1/2) (-(x+1/2)),
    hs (y-1/2) (-(x-1/2)), hs (y+1/2) (-(x+1/2)),
    hs (-(y-1/2)) (x+1/2), hs (-(y+1/2)) (x-1/2),
    hs (-(y+1/2)) (x+1/2), hs (-(y-1/2)) (x-1/2)]
  ring

theorem angular_formula (q : Square) {r : ℝ} (hr : 0 < r) :
    angular q r = diff4 (signedK (cap r)) q.a q.b := by
  rw [quarters]
  simp_rw [sector_cap hr]
  exact quad_diff _ (fun x y => by unfold cap; rw [add_comm]) _ _

lemma quad_symm (f : ℝ → ℝ → ℝ) (hs : ∀ x y, f x y = f y x) (a b : ℝ) :
    quad f a b = quad f (max |a| |b|) (min |a| |b|) := by
  have neg (x y : ℝ) : quad f (-x) y = quad f x y := by
    simp only [quad,neg_neg]
    rw [hs (-x) y,hs y x,hs x (-y),hs (-y) (-x)]
    ring
  have sw (x y : ℝ) : quad f x y = quad f y x := by
    simp only [quad]
    rw [hs x y,hs y (-x),hs (-x) (-y),hs (-y) x]
    ring
  have abs1 (x y : ℝ) : quad f |x| y = quad f x y := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,neg]
  rcases le_total |a| |b| with h|h
  · rw [max_eq_right h,min_eq_left h,abs1,sw b,abs1]
  · rw [max_eq_left h,min_eq_right h,abs1,sw a |b|,abs1,sw b a]

def canonical (q : Square) : Square := ⟨max |q.a| |q.b|, min |q.a| |q.b|,0⟩

lemma angular_canonical (q : Square) {r : ℝ} (hr : 0 < r) :
    angular q r = angular (canonical q) r := by
  have hs (x y : ℝ) : diff4 (cap r) x y = diff4 (cap r) y x := by
    unfold diff4 cap
    simp only [add_comm (width r (x+1/2)) _,add_comm (width r (x-1/2)) _]
    ring
  rw [quarters,quarters]
  simp_rw [sector_cap hr]
  exact quad_symm _ hs _ _

end
end Twelve
end

/-! ## Radial -/
section
namespace Twelve
open Real MeasureTheory Set
noncomputable section

lemma cong_open {f g : ℝ → ℝ} {a b : ℝ} (h : a ≤ b) (e : ∀ x ∈ Ioo a b, f x = g x) :
    (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le h,intervalIntegral.integral_of_le h,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo e

lemma int_weighted {f : ℝ → ℝ} {C : ℝ} (hm : Measurable f)
    (hb : ∀ t, |f t| ≤ C) (a b : ℝ) :
    IntervalIntegrable (fun t => t * f t) volume a b := by
  apply intervalIntegrable_iff.mpr
  have h : IntervalIntegrable (fun t : ℝ => |t| * C) volume a b :=
    (by fun_prop : Continuous (fun t : ℝ => |t| * C)).intervalIntegrable _ _
  apply (intervalIntegrable_iff.mp h).mono' (by exact (measurable_id.mul hm).aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hb t) (abs_nonneg t)

lemma width_integrable (c a b : ℝ) : IntervalIntegrable (fun t => t * width t c) volume a b := by
  apply int_weighted (C := π/2)
  · exact (Real.continuous_arcsin.measurable.comp (measurable_const.div measurable_id)).max measurable_const
  · intro t
    rw [abs_of_nonneg (width_mem _ _).1]
    exact (width_mem _ _).2

def primitive (a t : ℝ) := (t^2 * arcsin (a/t) + a * √(t^2-a^2))/2

lemma primitive_deriv {a t : ℝ} (ha : 0 ≤ a) (ht : a < t) :
    HasDerivAt (primitive a) (t * arcsin (a/t)) t := by
  have tp : 0 < t := ha.trans_lt ht
  have hsq : 0 < t^2-a^2 := by nlinarith
  have hrt : 0 < √(t^2-a^2) := Real.sqrt_pos.2 hsq
  have hl : -1 < a/t := by rw [lt_div_iff₀ tp]; linarith
  have hu : a/t < 1 := (div_lt_one tp).2 ht
  have hid := hasDerivAt_id' t
  have hd := (Real.hasDerivAt_arcsin hl.ne' hu.ne).comp t ((hasDerivAt_const t a).div hid tp.ne')
  have hd' := (((hid.pow 2).sub_const (a^2)).sqrt hsq.ne').const_mul a
  have hx := (((hid.pow 2).mul hd).add hd').div_const 2
  have eq : √(1-(a/t)^2) = √(t^2-a^2)/t := by
    rw [show 1-(a/t)^2 = (t^2-a^2)/t^2 by field_simp,
      Real.sqrt_div hsq.le, Real.sqrt_sq tp.le]
  simp only [Function.comp_def,Pi.pow_apply,eq] at hx
  convert (config := {preTransparency := .default, postTransparency := .default}) hx using 1
  field_simp
  ring

lemma width_pos_arg {t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a) :
    width t a = arcsin (a/t) := by
  exact max_eq_left (Real.arcsin_nonneg.mpr (div_nonneg ha ht.le))

lemma primitive_low {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (h : t ≤ a) :
    primitive a t = t^2 * (π/2) / 2 := by
  unfold primitive
  rw [Real.sqrt_eq_zero_of_nonpos (by nlinarith : t^2-a^2 ≤ 0)]
  rcases ht.eq_or_lt with h₀|hp
  · rw [← h₀]; ring
  · rw [arcsin_of_one_le ((one_le_div hp).2 h)]
    ring

lemma low_integral {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (h : t ≤ a) :
    (∫ x in (0:ℝ)..t, x * width x a) = primitive a t := by
  rw [primitive_low ha ht h]
  calc
    _ = ∫ x in (0:ℝ)..t, x * (π/2) := by
      apply cong_open ht
      intro x hx
      rw [width_pos_arg hx.1 ha, arcsin_of_one_le ((one_le_div hx.1).2 (hx.2.le.trans h))]
    _ = _ := by rw [intervalIntegral.integral_mul_const, integral_id]; ring

lemma primitive_integral {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    (∫ x in (0:ℝ)..t, x * width x a) = primitive a t := by
  rcases le_or_gt t a with h|h
  · exact low_integral ha ht h
  rw [← intervalIntegral.integral_add_adjacent_intervals (width_integrable a 0 a)
    (width_integrable a a t),low_integral ha ha le_rfl]
  have hc : ContinuousOn (primitive a) (Icc a t) := by
    rcases ha.eq_or_lt with h0|hp
    · rw [← h0]
      unfold primitive
      simp
      exact continuousOn_const
    · unfold primitive
      fun_prop (disch := intro x hx; exact (hp.trans_le hx.1).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.le hc
      (fun x hx => by rw [width_pos_arg (ha.trans_lt hx.1) ha]; exact primitive_deriv ha hx.1)
      (width_integrable a a t)]
  ring
end
end Twelve
end

/-! ## Disk -/
section
namespace Twelve
open Real MeasureTheory Set
noncomputable section

lemma cap_int (a b l u : ℝ) : IntervalIntegrable (fun t => t * cap t a b) volume l u := by
  apply int_weighted (C := π/2)
  · have m (x : ℝ) : Measurable (fun t => width t x) :=
      (Real.continuous_arcsin.measurable.comp (measurable_const.div measurable_id)).max measurable_const
    exact (((m a).add (m b)).sub measurable_const).max measurable_const
  · intro t
    rw [cap,abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [(width_mem t a).2,(width_mem t b).2]) pi_div_two_pos.le

lemma cap_switch {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) :
    (t^2 ≤ a^2 + b^2 → 0 ≤ width t a + width t b - π/2) ∧
    (a^2 + b^2 ≤ t^2 → width t a + width t b - π/2 ≤ 0) := by
  rw [width_pos_arg ht ha,width_pos_arg ht hb]
  have e : π/2 - arcsin (a/t) = arcsin √(1-(a/t)^2) :=
    (arccos_eq_pi_div_two_sub_arcsin _).symm.trans (arccos_eq_arcsin (div_nonneg ha ht.le))
  constructor
  · intro h
    have g : √(1-(a/t)^2) ≤ b/t := by
      refine sqrt_le_iff.mpr ⟨div_nonneg hb ht.le, ?_⟩
      field_simp
      linarith
    linarith [arcsin_le_arcsin g]
  · intro h
    have g : b/t ≤ √(1-(a/t)^2) := by
      apply le_sqrt_of_sq_le
      field_simp
      linarith
    linarith [arcsin_le_arcsin g]

def diskK (r a b : ℝ) :=
  if 0 ≤ a ∧ 0 ≤ b then
    if a^2+b^2 ≤ r^2 then a*b
    else primitive a r + primitive b r - r^2 * (π/2) / 2
  else 0

lemma integrate_arc {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 0 ≤ r) (h : r^2 ≤ a^2+b^2) :
    (∫ t in (0:ℝ)..r, t * cap t a b) =
      primitive a r + primitive b r - r^2 * (π/2) / 2 := by
  have hc : IntervalIntegrable (fun t : ℝ => t * (π/2)) volume 0 r :=
    (by fun_prop : Continuous (fun t : ℝ => t * (π/2))).intervalIntegrable _ _
  calc
    _ = ∫ t in (0:ℝ)..r, t * width t a + t * width t b - t * (π/2) := by
      apply cong_open hr
      intro t ht
      have hh := (cap_switch ha hb ht.1).1 (by nlinarith [ht.1,ht.2])
      rw [cap,max_eq_left hh]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_sub ((width_integrable a 0 r).add (width_integrable b 0 r)) hc,
        intervalIntegral.integral_add (width_integrable a 0 r) (width_integrable b 0 r),
        primitive_integral ha hr, primitive_integral hb hr, intervalIntegral.integral_mul_const,
        integral_id]
      ring

lemma integrate_full {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 0 ≤ r) (h : a^2+b^2 = r^2) :
    (∫ t in (0:ℝ)..r, t * cap t a b) = a*b := by
  rw [integrate_arc ha hb hr h.ge]
  rcases hr.eq_or_lt with h0|hp
  · have ea : a = 0 := by nlinarith
    have eb : b = 0 := by nlinarith
    rw [ea,eb,← h0]
    simp [primitive]
  have e := le_antisymm ((cap_switch ha hb hp).2 h.le) ((cap_switch ha hb hp).1 h.ge)
  rw [width_pos_arg hp ha, width_pos_arg hp hb] at e
  unfold primitive
  rw [show r^2-a^2 = b^2 by linarith,show r^2-b^2 = a^2 by linarith,
    sqrt_sq hb,sqrt_sq ha]
  linear_combination (r^2/2) * e

lemma diskK_formula {r : ℝ} (hr : 0 ≤ r) (a b : ℝ) :
    (∫ t in (0:ℝ)..r, t * cap t a b) = diskK r a b := by
  unfold diskK
  split
  · next h =>
      obtain ⟨ha,hb⟩ := h
      split
      · next he =>
        let s := √(a^2+b^2)
        have es : a^2+b^2 = s^2 := (sq_sqrt (by positivity)).symm
        have hs : s ≤ r := sqrt_le_iff.mpr ⟨hr,he⟩
        rw [← intervalIntegral.integral_add_adjacent_intervals (cap_int a b 0 s) (cap_int a b s r),
          integrate_full ha hb (sqrt_nonneg _) es]
        have hz : (∫ t in s..r, t * cap t a b) = ∫ _ in s..r, (0:ℝ) := by
          apply cong_open hs
          intro t ht
          have ht0 : 0 < t := lt_of_le_of_lt (sqrt_nonneg _) ht.1
          rw [cap,max_eq_right ((cap_switch ha hb ht0).2 (es.le.trans (pow_le_pow_left₀ (sqrt_nonneg _) ht.1.le 2))),mul_zero]
        rw [hz]
        simp
      · next he => exact integrate_arc ha hb hr (le_of_not_ge he)
  · next h =>
      have hz : (∫ t in (0:ℝ)..r, t * cap t a b) = ∫ _ in (0:ℝ)..r, (0:ℝ) := by
        apply cong_open hr
        intro t ht
        have neg (x : ℝ) (hx : x < 0) : width t x = 0 :=
          max_eq_right (arcsin_nonpos.mpr (div_nonpos_of_nonpos_of_nonneg hx.le ht.1.le))
        rw [cap,max_eq_right,mul_zero]
        rcases not_and_or.mp h with h|h
        · rw [neg a (lt_of_not_ge h)]
          linarith [(width_mem t b).2]
        · rw [neg b (lt_of_not_ge h)]
          linarith [(width_mem t a).2]
      rw [hz]
      simp
end
end Twelve
end

/-! ## Area -/
section
namespace Twelve
open Real MeasureTheory Set
noncomputable section

def disk (q : Square) (r : ℝ) := ∫ t in (0:ℝ)..r, t * angular q t

structure RadInt (r : ℝ) (f : ℝ → ℝ) (v : ℝ) : Prop where
  int : ∀ x y, IntervalIntegrable (fun t => t * f t) volume x y
  eq : (∫ t in (0:ℝ)..r, t * f t) = v

namespace RadInt
variable {r a b : ℝ} {f g : ℝ → ℝ}
lemma add (h : RadInt r f a) (k : RadInt r g b) :
    RadInt r (fun t => f t + g t) (a+b) := by
  constructor
  · intro x y
    simp_rw [mul_add]
    exact (h.int x y).add (k.int x y)
  · simp_rw [mul_add]
    rw [intervalIntegral.integral_add (h.int _ _) (k.int _ _), h.eq,k.eq]

lemma sub (h : RadInt r f a) (k : RadInt r g b) :
    RadInt r (fun t => f t - g t) (a-b) := by
  constructor
  · intro x y
    simp_rw [mul_sub]
    exact (h.int x y).sub (k.int x y)
  · simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub (h.int _ _) (k.int _ _), h.eq,k.eq]
end RadInt

lemma radial_signed {r : ℝ} (hr : 0 ≤ r) (x y : ℝ) :
    RadInt r (fun t => signedK (cap t) x y) (signedK (diskK r) x y) := by
  have h (a b : ℝ) : RadInt r (fun t => cap t a b) (diskK r a b) :=
    ⟨cap_int a b,diskK_formula hr a b⟩
  exact (((h x y).sub (h (-x) y)).sub (h x (-y))).add (h (-x) (-y))

lemma radial_four {r : ℝ} (hr : 0 ≤ r) (x y : ℝ) :
    RadInt r (fun t => diff4 (signedK (cap t)) x y) (diff4 (signedK (diskK r)) x y) := by
  have h := radial_signed hr
  exact (((h (x+1/2) (y+1/2)).add (h (x-1/2) (y-1/2))).sub
    (h (x-1/2) (y+1/2))).sub (h (x+1/2) (y-1/2))

theorem disk_formula {r : ℝ} (hr : 0 ≤ r) (q : Square) :
    disk q r = diff4 (signedK (diskK r)) q.a q.b := by
  rw [← (radial_four hr q.a q.b).eq]
  exact cong_open hr fun t ht => by rw [angular_formula q ht.1]

lemma ang_int (q : Square) {l u : ℝ} (hl : 0 ≤ l) (hu : l ≤ u) :
    IntervalIntegrable (fun t => t * angular q t) volume l u := by
  have h := (radial_four (hl.trans hu) q.a q.b).int l u
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hu] at h ⊢
  apply h.congr_fun _ measurableSet_Ioo
  intro t ht
  simp only [angular_formula q (hl.trans_lt ht.1)]

lemma disk_canonical (q : Square) {r : ℝ} (hr : 0 ≤ r) : disk q r = disk (canonical q) r :=
  cong_open hr fun t ht => by rw [angular_canonical q ht.1]

theorem annulus_cap {n : ℕ} {Q : Fin n → Square} {s l u : ℝ} (p : Packing Q s)
    (hl : 0 ≤ l) (hu : l ≤ u) :
    ∑ i, (disk (Q i) u - disk (Q i) l) ≤ π * (u^2-l^2) := by
  have h (q : Square) : disk q u - disk q l = ∫ t in l..u, t * angular q t := by
    unfold disk
    rw [← intervalIntegral.integral_add_adjacent_intervals (ang_int q le_rfl hl)
      (ang_int q hl hu),add_sub_cancel_left]
  have hint : ∀ i ∈ Finset.univ,
      IntervalIntegrable (fun t => t * angular (Q i) t) volume l u :=
    fun i _ => ang_int (Q i) hl hu
  have hs : IntervalIntegrable (fun t => ∑ i, t * angular (Q i) t) volume l u := by
    convert IntervalIntegrable.sum Finset.univ hint using 1
    ext t
    rw [Finset.sum_apply]
  have hp : IntervalIntegrable (fun t : ℝ => t * (2*π)) volume l u :=
    (by fun_prop : Continuous (fun t : ℝ => t * (2*π))).intervalIntegrable _ _
  simp_rw [h]
  rw [← intervalIntegral.integral_finsetSum hint]
  calc
    _ ≤ ∫ t in l..u, t * (2*π) := by
      apply intervalIntegral.integral_mono_on hu hs hp
      intro t ht
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (angular_cap p t) (hl.trans ht.1)
    _ = _ := by rw [intervalIntegral.integral_mul_const,integral_id]; ring
end
end Twelve
end

/-! ## Sharp -/
section
namespace Twelve
open Real MeasureTheory
noncomputable section
def P : Square := ⟨1/2,1/2,0⟩
def T : Square := ⟨3/2,1/2,0⟩

lemma cap_neg_left {r : ℝ} (hr : 0 < r) {x : ℝ} (hx : x ≤ 0) (y : ℝ) :
    cap r x y = 0 := by
  have h : width r x = 0 := max_eq_right (arcsin_nonpos.2
    (div_nonpos_of_nonpos_of_nonneg hx hr.le))
  rw [cap,h]
  exact max_eq_right (by linarith [(width_mem r y).2])

lemma cap_neg_right {r : ℝ} (hr : 0 < r) (x : ℝ) {y : ℝ} (hy : y ≤ 0) :
    cap r x y = 0 := by
  rw [show cap r x y = cap r y x by unfold cap; rw [add_comm]]
  exact cap_neg_left hr hy x

lemma signed_pos {r : ℝ} (hr : 0 < r) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    signedK (cap r) x y = cap r x y := by
  rw [signedK,cap_neg_left hr (neg_nonpos.mpr hx),cap_neg_right hr _ (neg_nonpos.mpr hy),
    cap_neg_left hr (neg_nonpos.mpr hx)]
  ring

theorem angular_cross {r : ℝ} (hr : 0 < r) (hr2 : r^2 ≤ 2) :
    4 * angular P r + 8 * angular T r = 2*π := by
  rw [angular_formula _ hr,angular_formula _ hr]
  norm_num [diff4,P,T]
  rw [signed_pos hr (by norm_num) (by norm_num),signed_pos hr (by norm_num) (by norm_num),
      signed_pos hr (by norm_num) (by norm_num),signed_pos hr (by norm_num) (by norm_num),
      signed_pos hr (by norm_num) (by norm_num),signed_pos hr (by norm_num) (by norm_num)]
  have hw : width r 2 = π/2 := by
    rw [width_pos_arg hr (by norm_num), arcsin_of_one_le ((one_le_div hr).2 (by nlinarith))]
  have h1 := (cap_switch (a := 1) (b := 1) (by norm_num) (by norm_num) hr).1 (by linarith)
  have h2 := (cap_switch (a := 2) (b := 1) (by norm_num) (by norm_num) hr).1 (by linarith)
  simp only [cap_neg_left hr (le_refl (0:ℝ)),cap_neg_right hr _ (le_refl (0:ℝ))]
  rw [cap, max_eq_left h1, cap, max_eq_left h2,hw]
  ring

theorem disk_cross {r : ℝ} (hr : 0 ≤ r) (hr2 : r^2 ≤ 2) :
    4 * disk P r + 8 * disk T r = π*r^2 := by
  unfold disk
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((ang_int P le_rfl hr).const_mul 4)
      ((ang_int T le_rfl hr).const_mul 8)]
  calc
    _ = ∫ t in (0:ℝ)..r, t * (2*π) := by
      apply cong_open hr
      intro t ht
      rw [← angular_cross ht.1 (by nlinarith [ht.1,ht.2])]
      ring
    _ = _ := by rw [intervalIntegral.integral_mul_const,integral_id]; ring
end
end Twelve
end

/-! ## Counting -/
section
namespace Twelve
open Finset
noncomputable section
open scoped Classical

def nInner (Q : Fin 12 → Square) :=
  (univ.filter fun i => (Q i).inner).card

def flag (q : Square) : ℝ := if q.inner then 1 else 0

theorem sum_flag (Q : Fin 12 → Square) :
    ∑ i, flag (Q i) = (nInner Q : ℝ) := by
  unfold flag nInner
  rw [← Finset.sum_filter]
  simp

theorem force_four {Q : Fin 12 → Square} {F : Square → ℝ} {E M : ℝ}
    (pos : 0 < E)
    (mass : ∑ i, F (Q i) ≤ M)
    (single : ∀ i, (M + E) / 12 < F (Q i) + E / 3 * flag (Q i)) :
    4 ≤ nInner Q := by
  have h := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin 12))
    (fun i _ => single i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_flag, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  by_contra! hb
  have h' : (nInner Q : ℝ) ≤ 3 := by
    exact_mod_cast (show nInner Q ≤ 3 by omega)
  norm_num at h
  nlinarith

def floorScore (a b : ℝ) (q : Square) := b + (a-b) * flag q

theorem saturation {Q : Fin 12 → Square} {G : Square → ℝ} {a b : ℝ}
    (four : 4 ≤ nInner Q)
    (gap : b < a)
    (mass : ∑ i, G (Q i) ≤ 4*a + 8*b)
    (single : ∀ i, floorScore a b (Q i) ≤ G (Q i)) :
    nInner Q = 4 ∧ ∀ i, G (Q i) = floorScore a b (Q i) := by
  have total : ∑ i, floorScore a b (Q i) = 12*b + (a-b) * nInner Q := by
    unfold floorScore
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_flag]
    simp
  have h := Finset.sum_le_sum (s := univ) (fun i _ => single i)
  have h4 : (4:ℝ) ≤ nInner Q := by exact_mod_cast four
  have heq : (nInner Q : ℝ) = 4 := by
    by_contra hne
    have hh := lt_of_le_of_ne h4 (Ne.symm hne)
    nlinarith
  refine ⟨by exact_mod_cast heq, ?_⟩
  rw [heq] at total
  have e : ∑ i, floorScore a b (Q i) = ∑ i, G (Q i) := by linarith
  intro i
  exact ((Finset.sum_eq_sum_iff_of_le (fun j _ => single j)).mp e i (mem_univ _)).symm

/- Two types of position, up to independent signs and exchange of axes. -/
def InnerPose (q : Square) := |q.a| = 1/2 ∧ |q.b| = 1/2

def OuterPose (q : Square) :=
  (|q.a| = 3/2 ∧ |q.b| = 1/2) ∨ (|q.b| = 3/2 ∧ |q.a| = 1/2)

theorem outer_hits (q : Square) (h : OuterPose q) : q.far = 5 := by
  unfold Square.far
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rw [h₁,h₂] <;> norm_num

structure Bounds where
  F : Square → ℝ
  G : Square → ℝ
  M : ℝ
  E : ℝ
  a : ℝ
  b : ℝ
  pos : 0 < E
  gap : b < a
  capA : ∀ Q : Fin 12 → Square, Packing Q 5 → ∑ i, F (Q i) ≤ M
  capB : ∀ Q : Fin 12 → Square, Packing Q 5 → ∑ i, G (Q i) ≤ 4*a + 8*b
  lowA : ∀ q, q.far ≤ 5 → (M + E) / 12 < F q + E / 3 * flag q
  lowB : ∀ q, q.far ≤ 5 → floorScore a b q ≤ G q
  rigid : ∀ q, q.far ≤ 5 → G q = floorScore a b q →
    (q.inner → InnerPose q) ∧ (¬q.inner → OuterPose q)

theorem classified (B : Bounds) {Q : Fin 12 → Square} (p : Packing Q 5) :
    nInner Q = 4 ∧ ∀ i, ((Q i).inner → InnerPose (Q i)) ∧
      (¬(Q i).inner → OuterPose (Q i)) := by
  have hf := fun i => (containment (Q i) 5).mp (p.1 i)
  have hk := force_four B.pos (B.capA Q p) (fun i => B.lowA _ (hf i))
  have hs := saturation hk B.gap (B.capB Q p) (fun i => B.lowB _ (hf i))
  exact ⟨hs.1, fun i => B.rigid _ (hf i) (hs.2 i)⟩

theorem optimum_of_bounds (B : Bounds) : IsLeast {s : ℝ | feasible s} 5 := by
  refine ⟨feasible_five, ?_⟩
  rintro s ⟨Q,hQ⟩
  by_contra! hs
  have p : Packing Q 5 := ⟨fun i z hz => (hQ.1 i z hz).trans hs.le, hQ.2⟩
  obtain ⟨h4,hh⟩ := classified B p
  have all : ∀ i, (Q i).inner := by
    intro i
    by_contra hn
    have h := (containment (Q i) s).mp (hQ.1 i)
    rw [outer_hits _ ((hh i).2 hn)] at h
    exact hs.not_ge h
  unfold nInner at h4
  simp [all] at h4

end
end Twelve
end

/-! ## Charge -/
section
namespace Twelve
open Real MeasureTheory
noncomputable section

structure Charge where
  score : Square → ℝ
  budget : ℝ
  cap : ∀ Q : Fin 12 → Square, Packing Q 5 → ∑ i, score (Q i) ≤ budget
  canon : ∀ q : Square, score q = score (canonical q)

namespace Charge
def tight (c : Charge) := c.budget = 4*c.score P + 8*c.score T

def arc (r : ℝ) (hr : 0 < r) : Charge where
  score q := angular q r
  budget := 2*π
  cap _ p := angular_cap p r
  canon q := angular_canonical q hr

def band (l u : ℝ) (hl : 0 ≤ l) (hu : l ≤ u) : Charge where
  score q := disk q u - disk q l
  budget := π*(u^2-l^2)
  cap _ p := annulus_cap p hl hu
  canon q := by rw [disk_canonical q (hl.trans hu),disk_canonical q hl]

def add (c d : Charge) : Charge where
  score q := c.score q + d.score q
  budget := c.budget + d.budget
  cap Q p := by
    rw [Finset.sum_add_distrib]
    exact add_le_add (c.cap Q p) (d.cap Q p)
  canon q := by rw [c.canon q,d.canon q]

def scale (w : ℝ) (hw : 0 ≤ w) (c : Charge) : Charge where
  score q := w * c.score q
  budget := w * c.budget
  cap Q p := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (c.cap Q p) hw
  canon q := by rw [c.canon q]

lemma tight_arc (r : ℝ) (hr : 0 < r) (h : r^2 ≤ 2) : (arc r hr).tight :=
  (angular_cross hr h).symm

lemma tight_band (l u : ℝ) (hl : 0 ≤ l) (hu : l ≤ u) (h : u^2 ≤ 2) :
    (band l u hl hu).tight := by
  unfold tight band
  dsimp
  linarith [disk_cross (hl.trans hu) h, disk_cross hl (by nlinarith)]

lemma tight_add {c d : Charge} (hc : c.tight) (hd : d.tight) : (add c d).tight := by
  unfold tight at *
  simp only [add,hc,hd]
  ring

lemma tight_scale (w : ℝ) (hw : 0 ≤ w) {c : Charge} (hc : c.tight) :
    (scale w hw c).tight := by
  unfold tight at *
  simp only [scale,hc]
  ring
end Charge

def zone (x y : ℝ) := 0 ≤ y ∧ y ≤ x ∧ (x+1/2)^2+(y+1/2)^2 ≤ 5
def xy (x y : ℝ) : Square := ⟨x,y,0⟩
lemma canon_zone (q : Square) (h : q.far ≤ 5) :
    zone (canonical q).a (canonical q).b := by
  unfold Square.far at h
  simp only [zone,canonical]
  refine ⟨le_min (abs_nonneg _) (abs_nonneg _), (min_le_left _ _).trans (le_max_left _ _),?_⟩
  rcases le_total |q.a| |q.b| with h'|h'
  · rw [max_eq_right h',min_eq_left h',add_comm]
    exact h
  · rw [max_eq_left h',min_eq_right h']
    exact h

lemma canon_inner (q : Square) : (canonical q).inner ↔ q.inner := by
  unfold canonical Square.inner
  dsimp
  rcases le_total |q.a| |q.b| with h|h
  · rw [max_eq_right h,min_eq_left h,add_comm,sq_abs,sq_abs]
  · rw [max_eq_left h,min_eq_right h,sq_abs,sq_abs]

lemma canon_flag (q : Square) : flag (canonical q) = flag q := by
  by_cases h : q.inner
  · rw [flag,flag,ite_eq_left ((canon_inner q).mpr h),ite_eq_left h]
  · rw [flag,flag,ite_eq_right (mt (canon_inner q).mp h),ite_eq_right h]

lemma canon_rigid (q : Square)
    (hp : q.inner → canonical q = P) (ht : ¬q.inner → canonical q = T) :
    (q.inner → InnerPose q) ∧ (¬q.inner → OuterPose q) := by
  simp only [canonical,P,T,Square.mk.injEq,and_true] at hp ht
  constructor
  · intro h
    obtain ⟨a,b⟩ := hp h
    unfold InnerPose
    rcases le_total |q.a| |q.b| with e|e
    · rw [max_eq_right e] at a
      rw [min_eq_left e] at b
      exact ⟨b,a⟩
    · rw [max_eq_left e] at a
      rw [min_eq_right e] at b
      exact ⟨a,b⟩
  · intro h
    obtain ⟨a,b⟩ := ht h
    rcases le_total |q.a| |q.b| with e|e
    · rw [max_eq_right e] at a
      rw [min_eq_left e] at b
      exact Or.inr ⟨a,b⟩
    · rw [max_eq_left e] at a
      rw [min_eq_right e] at b
      exact Or.inl ⟨a,b⟩
end
end Twelve
end

/-! ## Weights -/
section
namespace Twelve
open Real Charge
noncomputable section

def extraMass : ℝ := 2*π*(14668361034/10000000000)

def wt127 : ℝ :=
  ((1244173606/10000000000)*(1/(2*√((124/100)^2-1))-1/(124/100)) +
    (66099880/10000000000)*(1/(2*√((125/100)^2-1))-1/(125/100)) +
    (269370551/10000000000)*(1/(2*√((128/100)^2-1))-1/(128/100)) +
    (349325112/10000000000)*(1/(2*√((132/100)^2-1))-1/(132/100)) +
    (-265679889/10000000000)*(√((105/100)^2-1)/2-(105/100)+1) +
    (300520443/10000000000)*(√((110/100)^2-1)/2-(110/100)+1) +
    (-144343689/10000000000)*(√((112/100)^2-1)/2-(112/100)+1) +
    (-8279523065/10000000000)*(√((113/100)^2-1)/2-(113/100)+1) +
    (13368422375/10000000000)*(√((114/100)^2-1)/2-(114/100)+1)) / (-(1/(2*√((127/100)^2-1))-1/(127/100)))

def wt57 : ℝ :=
  ((361436280/10000000000)*(-1/(58/100)) +
    (163219433/10000000000)*(-1/(70/100)) +
    (1244173606/10000000000)/√((124/100)^2-1) +
    (66099880/10000000000)/√((125/100)^2-1) +
    (269370551/10000000000)/√((128/100)^2-1) +
    (349325112/10000000000)/√((132/100)^2-1) +
    wt127/√((127/100)^2-1) +
    (3738938098/10000000000)*(-(18/100)) +
    (76935855/10000000000)*(-(95/100)) +
    (191269751/10000000000)*(-(97/100)) +
    (-239953142/10000000000)*(-(98/100)) +
    (32624977/10000000000)*(-(99/100)) +
    (-265679889/10000000000)*(√((105/100)^2-1)-1) +
    (300520443/10000000000)*(√((110/100)^2-1)-1) +
    (-144343689/10000000000)*(√((112/100)^2-1)-1) +
    (-8279523065/10000000000)*(√((113/100)^2-1)-1) +
    (13368422375/10000000000)*(√((114/100)^2-1)-1)) * (57/100)

def priceA : Charge :=
  (Charge.add
   (Charge.add
   (Charge.add
   (scale (2955235135/10000000000) (by norm_num) (arc (20/100) (by norm_num)))
   (Charge.add
   (scale (622377870/10000000000) (by norm_num) (arc (44/100) (by norm_num)))
   (scale (11086314513/10000000000) (by norm_num) (arc (54/100) (by norm_num)))))
   (Charge.add
   (scale (542913401/10000000000) (by norm_num) (arc (56/100) (by norm_num)))
   (Charge.add
   (scale (11727426578/10000000000) (by norm_num) (arc (123/100) (by norm_num)))
   (scale (21615044889/10000000000) (by norm_num) (arc (128/100) (by norm_num))))))
   (Charge.add
   (Charge.add
   (scale (7723453843/10000000000) (by norm_num) (arc (136/100) (by norm_num)))
   (Charge.add
   (scale (13129167069/10000000000) (by norm_num) (arc (140/100) (by norm_num)))
   (scale (7285467437/10000000000) (by norm_num) (arc (144/100) (by norm_num)))))
   (Charge.add
   (Charge.add
   (scale (4865329067/10000000000) (by norm_num) (arc (149/100) (by norm_num)))
   (scale (16952833841/10000000000) (by norm_num) (arc (154/100) (by norm_num))))
   (Charge.add
   (scale (2769430190/10000000000) (by norm_num) (arc (160/100) (by norm_num)))
   (scale (3204398918/10000000000) (by norm_num) (arc (166/100) (by norm_num)))))))

def priceB : Charge :=
  (Charge.add
   (Charge.add
   (Charge.add
   (Charge.add
   (scale (361436280/10000000000) (by positivity) (arc (58/100) (by norm_num)))
   (scale (163219433/10000000000) (by positivity) (arc (70/100) (by norm_num))))
   (Charge.add
   (scale (1244173606/10000000000) (by positivity) (arc (124/100) (by norm_num)))
   (scale (66099880/10000000000) (by positivity) (arc (125/100) (by norm_num)))))
   (Charge.add
   (Charge.add
   (scale (269370551/10000000000) (by positivity) (arc (128/100) (by norm_num)))
   (scale (349325112/10000000000) (by positivity) (arc (132/100) (by norm_num))))
   (Charge.add
   (scale (|wt57|) (by positivity) (arc (57/100) (by norm_num)))
   (Charge.add
   (scale (|wt127|) (by positivity) (arc (127/100) (by norm_num)))
   (scale (8779211714/10000000000) (by positivity) (band (0/100) (18/100) (by norm_num) (by norm_num)))))))
   (Charge.add
   (Charge.add
   (Charge.add
   (scale (5040273616/10000000000) (by positivity) (band (18/100) (95/100) (by norm_num) (by norm_num)))
   (scale (4963337761/10000000000) (by positivity) (band (95/100) (97/100) (by norm_num) (by norm_num))))
   (Charge.add
   (scale (4772068010/10000000000) (by positivity) (band (97/100) (98/100) (by norm_num) (by norm_num)))
   (scale (5012021152/10000000000) (by positivity) (band (98/100) (99/100) (by norm_num) (by norm_num)))))
   (Charge.add
   (Charge.add
   (scale (4979396175/10000000000) (by positivity) (band (99/100) (105/100) (by norm_num) (by norm_num)))
   (scale (5245076064/10000000000) (by positivity) (band (105/100) (110/100) (by norm_num) (by norm_num))))
   (Charge.add
   (scale (4944555621/10000000000) (by positivity) (band (110/100) (112/100) (by norm_num) (by norm_num)))
   (Charge.add
   (scale (5088899310/10000000000) (by positivity) (band (112/100) (113/100) (by norm_num) (by norm_num)))
   (scale (13368422375/10000000000) (by positivity) (band (113/100) (114/100) (by norm_num) (by norm_num))))))))

theorem priceB_tight : priceB.tight := by
  unfold priceB
  repeat' first | apply tight_add | apply tight_scale | apply tight_arc | apply tight_band | norm_num

theorem extraMass_pos : 0 < extraMass := by unfold extraMass; positivity

end
end Twelve
end

/-! ## Roots -/
section
namespace Twelve
open Real
noncomputable section
set_option maxHeartbeats 2000000

lemma root105 : 3201562118716424343244108837/10000000000000000000000000000 ≤ √((105/100:ℝ)^2-1) ∧ √((105/100:ℝ)^2-1) ≤ 3201562118716424343244108838/10000000000000000000000000000 := by
  constructor
  · apply Real.le_sqrt_of_sq_le
    norm_num
  · rw [Real.sqrt_le_iff]
    norm_num

lemma root110 : 4582575694955840006588047193/10000000000000000000000000000 ≤ √((110/100:ℝ)^2-1) ∧ √((110/100:ℝ)^2-1) ≤ 4582575694955840006588047194/10000000000000000000000000000 := by
  constructor
  · apply Real.le_sqrt_of_sq_le
    norm_num
  · rw [Real.sqrt_le_iff]
    norm_num

lemma root112 : 5043808085167396612491450333/10000000000000000000000000000 ≤ √((112/100:ℝ)^2-1) ∧ √((112/100:ℝ)^2-1) ≤ 5043808085167396612491450334/10000000000000000000000000000 := by
  constructor
  · apply Real.le_sqrt_of_sq_le
    norm_num
  · rw [Real.sqrt_le_iff]
    norm_num

lemma root113 : 5262128846769147670107089189/10000000000000000000000000000 ≤ √((113/100:ℝ)^2-1) ∧ √((113/100:ℝ)^2-1) ≤ 5262128846769147670107089190/10000000000000000000000000000 := by
  constructor
  · apply Real.le_sqrt_of_sq_le
    norm_num
  · rw [Real.sqrt_le_iff]
    norm_num

lemma root114 : 5473572873361603468403228010/10000000000000000000000000000 ≤ √((114/100:ℝ)^2-1) ∧ √((114/100:ℝ)^2-1) ≤ 5473572873361603468403228011/10000000000000000000000000000 := by
  constructor
  · apply Real.le_sqrt_of_sq_le
    norm_num
  · rw [Real.sqrt_le_iff]
    norm_num

lemma root124 : 7332121111929344010540875509/10000000000000000000000000000 ≤ √((124/100:ℝ)^2-1) ∧ √((124/100:ℝ)^2-1) ≤ 7332121111929344010540875510/10000000000000000000000000000 := by
  constructor
  · apply Real.le_sqrt_of_sq_le
    norm_num
  · rw [Real.sqrt_le_iff]
    norm_num

lemma inv124 : 10000000000000000000000000000/7332121111929344010540875510 ≤ 1/√((124/100:ℝ)^2-1) ∧ 1/√((124/100:ℝ)^2-1) ≤ 10000000000000000000000000000/7332121111929344010540875509 := by
  have p : 0 < √((124/100:ℝ)^2-1) := lt_of_lt_of_le (by norm_num) root124.1
  rw [le_div_iff₀ p,div_le_iff₀ p]
  constructor <;> linarith [root124.1,root124.2]

lemma root125 : 7500000000000000000000000000/10000000000000000000000000000 ≤ √((125/100:ℝ)^2-1) ∧ √((125/100:ℝ)^2-1) ≤ 7500000000000000000000000001/10000000000000000000000000000 := by
  constructor
  · apply Real.le_sqrt_of_sq_le
    norm_num
  · rw [Real.sqrt_le_iff]
    norm_num

lemma inv125 : 10000000000000000000000000000/7500000000000000000000000001 ≤ 1/√((125/100:ℝ)^2-1) ∧ 1/√((125/100:ℝ)^2-1) ≤ 10000000000000000000000000000/7500000000000000000000000000 := by
  have p : 0 < √((125/100:ℝ)^2-1) := lt_of_lt_of_le (by norm_num) root125.1
  rw [le_div_iff₀ p,div_le_iff₀ p]
  constructor <;> linarith [root125.1,root125.2]

lemma root127 : 7828793010419933180723068837/10000000000000000000000000000 ≤ √((127/100:ℝ)^2-1) ∧ √((127/100:ℝ)^2-1) ≤ 7828793010419933180723068838/10000000000000000000000000000 := by
  constructor
  · apply Real.le_sqrt_of_sq_le
    norm_num
  · rw [Real.sqrt_le_iff]
    norm_num

lemma inv127 : 10000000000000000000000000000/7828793010419933180723068838 ≤ 1/√((127/100:ℝ)^2-1) ∧ 1/√((127/100:ℝ)^2-1) ≤ 10000000000000000000000000000/7828793010419933180723068837 := by
  have p : 0 < √((127/100:ℝ)^2-1) := lt_of_lt_of_le (by norm_num) root127.1
  rw [le_div_iff₀ p,div_le_iff₀ p]
  constructor <;> linarith [root127.1,root127.2]

lemma root128 : 7989993742175271566312152931/10000000000000000000000000000 ≤ √((128/100:ℝ)^2-1) ∧ √((128/100:ℝ)^2-1) ≤ 7989993742175271566312152932/10000000000000000000000000000 := by
  constructor
  · apply Real.le_sqrt_of_sq_le
    norm_num
  · rw [Real.sqrt_le_iff]
    norm_num

lemma inv128 : 10000000000000000000000000000/7989993742175271566312152932 ≤ 1/√((128/100:ℝ)^2-1) ∧ 1/√((128/100:ℝ)^2-1) ≤ 10000000000000000000000000000/7989993742175271566312152931 := by
  have p : 0 < √((128/100:ℝ)^2-1) := lt_of_lt_of_le (by norm_num) root128.1
  rw [le_div_iff₀ p,div_le_iff₀ p]
  constructor <;> linarith [root128.1,root128.2]

lemma root132 : 8616263691415206450001136786/10000000000000000000000000000 ≤ √((132/100:ℝ)^2-1) ∧ √((132/100:ℝ)^2-1) ≤ 8616263691415206450001136787/10000000000000000000000000000 := by
  constructor
  · apply Real.le_sqrt_of_sq_le
    norm_num
  · rw [Real.sqrt_le_iff]
    norm_num

lemma inv132 : 10000000000000000000000000000/8616263691415206450001136787 ≤ 1/√((132/100:ℝ)^2-1) ∧ 1/√((132/100:ℝ)^2-1) ≤ 10000000000000000000000000000/8616263691415206450001136786 := by
  have p : 0 < √((132/100:ℝ)^2-1) := lt_of_lt_of_le (by norm_num) root132.1
  rw [le_div_iff₀ p,div_le_iff₀ p]
  constructor <;> linarith [root132.1,root132.2]

theorem wt127_box :
    274282195192168739/1000000000000000000 ≤ wt127 ∧
    wt127 ≤ 274282195192168741/1000000000000000000 := by
  have dbl (z : ℝ) : 1/(2*z) = 1/2*(1/z) := by ring
  have hp : 0 < -(1/(2*√((127/100:ℝ)^2-1))-1/(127/100)) := by
    rw [dbl]
    linarith [inv127.2]
  unfold wt127
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  simp only [dbl]
  constructor <;> linarith only [root105.1, root105.2, root110.1, root110.2, root112.1, root112.2, root113.1, root113.2, root114.1, root114.2, inv124.1, inv124.2, inv125.1, inv125.2, inv127.1, inv127.2, inv128.1, inv128.2, inv132.1, inv132.2]

theorem wt57_box :
    137195403321634918/1000000000000000000 ≤ wt57 ∧
    wt57 ≤ 137195403321634924/1000000000000000000 := by
  have hl := mul_le_mul wt127_box.1 inv127.1 (by norm_num) (by linarith [wt127_box.1])
  have hu := mul_le_mul wt127_box.2 inv127.2 (by positivity) (by norm_num)
  have splitD (w z : ℝ) : w/z = w * (1/z) := by ring
  unfold wt57
  rw [splitD (1244173606/10000000000) (√((124/100:ℝ)^2-1))]
  rw [splitD (66099880/10000000000) (√((125/100:ℝ)^2-1))]
  rw [splitD (269370551/10000000000) (√((128/100:ℝ)^2-1))]
  rw [splitD (349325112/10000000000) (√((132/100:ℝ)^2-1))]
  rw [splitD wt127 (√((127/100:ℝ)^2-1))]
  constructor <;> linarith only [hl,hu,root105.1, root105.2, root110.1, root110.2, root112.1, root112.2, root113.1, root113.2, root114.1, root114.2, inv124.1, inv124.2, inv125.1, inv125.2, inv127.1, inv127.2, inv128.1, inv128.2, inv132.1, inv132.2]

end
end Twelve
end

/-! ## GapLemmas -/
section
namespace Twelve
open Real MeasureTheory Charge
noncomputable section

theorem angular_nonnegative (q : Square) (r : ℝ) : 0 ≤ angular q r := by
  apply intervalIntegral.integral_nonneg (by positivity)
  intro t _
  simp only [onRay,Set.indicator]
  split <;> norm_num

theorem disk_mono (q : Square) {l u : ℝ} (hl : 0 ≤ l) (hu : l ≤ u) : disk q l ≤ disk q u := by
  unfold disk
  rw [← intervalIntegral.integral_add_adjacent_intervals (ang_int q le_rfl hl) (ang_int q hl hu)]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hu
    (fun t ht => mul_nonneg (hl.trans ht.1) (angular_nonnegative _ _)))

lemma angular_P {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) : angular P r = π/2 := by
  rw [angular_formula _ hr]
  norm_num [diff4,P]
  simp only [signed_pos hr (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 1),
    signed_pos hr (le_refl 0) (by norm_num : (0:ℝ) ≤ 1),
    signed_pos hr (le_refl 0) (le_refl 0),signed_pos hr (by norm_num : (0:ℝ) ≤ 1) (le_refl 0),
    cap_neg_left hr (le_refl (0:ℝ)),cap_neg_right hr _ (le_refl (0:ℝ))]
  rw [cap,width_pos_arg hr (by norm_num), arcsin_of_one_le ((one_le_div hr).2 hu),
    max_eq_left (by linarith [pi_pos])]
  ring

lemma disk_P {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) : disk P r = π*r^2/4 := by
  unfold disk
  calc
    _ = ∫ t in (0:ℝ)..r, t * (π/2) := by
      apply cong_open hr
      intro t ht
      rw [angular_P ht.1 (ht.2.le.trans hu)]
    _ = _ := by rw [intervalIntegral.integral_mul_const,integral_id]; ring

def Slack (c : Charge) (t : ℝ) : Prop := t * π ≤ 12*c.score P - c.budget

lemma slack_add {c d : Charge} {u v : ℝ} (h : Slack c u) (k : Slack d v) :
    Slack (Charge.add c d) (u+v) := by
  unfold Slack at *
  simp only [Charge.add]
  linarith

lemma slack_scale {c : Charge} {t : ℝ} (w : ℝ) (hw : 0 ≤ w) (h : Slack c t) :
    Slack (scale w hw c) (w*t) := by
  unfold Slack at *
  simp only [scale]
  linarith only [mul_le_mul_of_nonneg_left h hw]

lemma small_arc (r : ℝ) (hr : 0 < r) (hu : r ≤ 1) : Slack (arc r hr) 4 := by
  simp only [Slack,arc,angular_P hr hu]
  linarith
lemma large_arc (r : ℝ) (hr : 0 < r) : Slack (arc r hr) (-2) := by
  simp only [Slack,arc]
  linarith [angular_nonnegative P r]
lemma small_band (l u : ℝ) (hl : 0 ≤ l) (hu : l ≤ u) (h : u ≤ 1) :
    Slack (band l u hl hu) (2*(u^2-l^2)) := by
  simp only [Slack,band,disk_P hl (hu.trans h),disk_P (hl.trans hu) h]
  linarith
lemma large_band (l u : ℝ) (hl : 0 ≤ l) (hu : l ≤ u) :
    Slack (band l u hl hu) (-(u^2-l^2)) := by
  simp only [Slack,band]
  linarith [disk_mono P hl hu]
end
end Twelve
end

/-! ## Reduction -/
section
namespace Twelve
open Real
noncomputable section

/- The remaining inequalities only involve two real coordinates. -/
def FirstTest : Prop := ∀ x y, zone x y →
  (priceA.budget + extraMass)/12 < priceA.score (xy x y) + extraMass/3 * flag (xy x y)

def CentralTest : Prop := ∀ x y, zone x y → x^2+y^2 ≤ 1 →
  priceB.score P ≤ priceB.score (xy x y) ∧
  (priceB.score (xy x y) = priceB.score P → xy x y = P)

def OuterTest : Prop := ∀ x y, zone x y → 1 < x^2+y^2 →
  priceB.score T ≤ priceB.score (xy x y) ∧
  (priceB.score (xy x y) = priceB.score T → xy x y = T)

theorem first_reduction (ha : FirstTest) (q : Square) (hf : q.far ≤ 5) :
    (priceA.budget+extraMass)/12 < priceA.score q + extraMass/3 * flag q := by
  rw [priceA.canon q, ← canon_flag q]
  exact ha _ _ (canon_zone q hf)

theorem central_reduction (h : CentralTest) (q : Square) (hf : q.far ≤ 5)
    (hI : q.inner) : priceB.score P ≤ priceB.score q ∧
    (priceB.score q = priceB.score P → InnerPose q) := by
  rw [priceB.canon q]
  obtain ⟨hl,he⟩ := h _ _ (canon_zone q hf) ((canon_inner q).mpr hI)
  exact ⟨hl,fun hh => (canon_rigid q (fun _ => he hh) (fun hn => (hn hI).elim)).1 hI⟩

theorem outer_reduction (h : OuterTest) (q : Square) (hf : q.far ≤ 5)
    (hO : ¬ q.inner) : priceB.score T ≤ priceB.score q ∧
    (priceB.score q = priceB.score T → OuterPose q) := by
  rw [priceB.canon q]
  obtain ⟨hl,he⟩ := h _ _ (canon_zone q hf) (lt_of_not_ge (mt (canon_inner q).mp hO))
  exact ⟨hl,fun hh => (canon_rigid q (fun hi => (hO hi).elim) (fun _ => he hh)).2 hO⟩

def fromTests (ha : FirstTest) (hi : CentralTest) (ho : OuterTest)
    (gap : priceB.score T < priceB.score P) : Bounds where
  F := priceA.score
  G := priceB.score
  M := priceA.budget
  E := extraMass
  a := priceB.score P
  b := priceB.score T
  pos := extraMass_pos
  gap := gap
  capA := priceA.cap
  capB Q p := (priceB.cap Q p).trans_eq priceB_tight
  lowA := first_reduction ha
  lowB q hf := by
    unfold floorScore flag
    split
    · next h => simpa only [mul_one,add_sub_cancel] using
        (show priceB.score T + (priceB.score P - priceB.score T) * 1 ≤ priceB.score q by
          linarith only [(central_reduction hi q hf h).1])
    · next h => simpa using (outer_reduction ho q hf h).1
  rigid q hf he := by
    unfold floorScore flag at he
    split at he
    · next h =>
        exact ⟨fun _ => (central_reduction hi q hf h).2 (by linarith only [he]),
          fun hn => (hn h).elim⟩
    · next h =>
        exact ⟨fun hh => (h hh).elim,
          fun _ => (outer_reduction ho q hf h).2 (by simpa using he)⟩

theorem reduction (ha : FirstTest) (hi : CentralTest) (ho : OuterTest)
    (gap : priceB.score T < priceB.score P) :
    IsLeast {s : ℝ | feasible s} 5 := optimum_of_bounds (fromTests ha hi ho gap)

end
end Twelve
end

/-! ## Gap -/
section
namespace Twelve
open Real Charge
noncomputable section
set_option maxHeartbeats 3000000

theorem gap : priceB.score T < priceB.score P := by
  have hc : ∀ c t, Slack c t → 0 < t → 4*c.score P + 8*c.score T = c.budget →
      c.score T < c.score P := by
    intro c t h ht he
    unfold Slack at h
    linarith only [mul_pos ht pi_pos,h,he]
  refine hc priceB _ (slack_add
   (slack_add
   (slack_add
   (slack_add
   (slack_scale (361436280/10000000000) (by positivity) (small_arc (58/100) (by norm_num) (by norm_num)))
   (slack_scale (163219433/10000000000) (by positivity) (small_arc (70/100) (by norm_num) (by norm_num))))
   (slack_add
   (slack_scale (1244173606/10000000000) (by positivity) (large_arc (124/100) (by norm_num)))
   (slack_scale (66099880/10000000000) (by positivity) (large_arc (125/100) (by norm_num)))))
   (slack_add
   (slack_add
   (slack_scale (269370551/10000000000) (by positivity) (large_arc (128/100) (by norm_num)))
   (slack_scale (349325112/10000000000) (by positivity) (large_arc (132/100) (by norm_num))))
   (slack_add
   (slack_scale (|wt57|) (by positivity) (small_arc (57/100) (by norm_num) (by norm_num)))
   (slack_add
   (slack_scale (|wt127|) (by positivity) (large_arc (127/100) (by norm_num)))
   (slack_scale (8779211714/10000000000) (by positivity) (small_band (0/100) (18/100) (by norm_num) (by norm_num) (by norm_num)))))))
   (slack_add
   (slack_add
   (slack_add
   (slack_scale (5040273616/10000000000) (by positivity) (small_band (18/100) (95/100) (by norm_num) (by norm_num) (by norm_num)))
   (slack_scale (4963337761/10000000000) (by positivity) (small_band (95/100) (97/100) (by norm_num) (by norm_num) (by norm_num))))
   (slack_add
   (slack_scale (4772068010/10000000000) (by positivity) (small_band (97/100) (98/100) (by norm_num) (by norm_num) (by norm_num)))
   (slack_scale (5012021152/10000000000) (by positivity) (small_band (98/100) (99/100) (by norm_num) (by norm_num) (by norm_num)))))
   (slack_add
   (slack_add
   (slack_scale (4979396175/10000000000) (by positivity) (large_band (99/100) (105/100) (by norm_num) (by norm_num)))
   (slack_scale (5245076064/10000000000) (by positivity) (large_band (105/100) (110/100) (by norm_num) (by norm_num))))
   (slack_add
   (slack_scale (4944555621/10000000000) (by positivity) (large_band (110/100) (112/100) (by norm_num) (by norm_num)))
   (slack_add
   (slack_scale (5088899310/10000000000) (by positivity) (large_band (112/100) (113/100) (by norm_num) (by norm_num)))
   (slack_scale (13368422375/10000000000) (by positivity) (large_band (113/100) (114/100) (by norm_num) (by norm_num)))))))) ?_ priceB_tight.symm
  have p := wt57_box.1
  have q := wt127_box.2
  have hp : 0 < wt57 := by linarith only [p]
  have hq : 0 < wt127 := by linarith only [wt127_box.1]
  rw [abs_of_pos hp,abs_of_pos hq]
  norm_num
  linarith only [p,q]

theorem least_of_tests (ha : FirstTest) (hi : CentralTest) (ho : OuterTest) :
    IsLeast {s : ℝ | feasible s} 5 := reduction ha hi ho gap
end
end Twelve
end

/-! ## RigidBase -/
section
/- Elementary Euclidean facts for uniqueness of the equality configuration. -/
namespace Twelve.Rigid
noncomputable section
open Real

def center (q : Square) : Point := frame (-q.θ) (q.a, q.b)

theorem local_center (q : Square) : frame q.θ (center q) = (q.a, q.b) :=
  frame_inv _ _

theorem inside_center (q : Square) : q.inside (center q) := by
  simp [Square.inside, local_center]

theorem norm_center (q : Square) : norm2 (center q) = q.a^2 + q.b^2 := norm_frame _ _

theorem frame_zero (p : Point) : frame 0 p = p := by simp [frame]

theorem frame_add (α β : ℝ) (p : Point) : frame (α + β) p = frame α (frame β p) := by
  ext <;> simp only [frame, cos_add, sin_add] <;> ring

theorem frame_sub (α : ℝ) (u v : Point) : frame α (u - v) = frame α u - frame α v := by
  ext <;> simp only [frame, Prod.fst_sub, Prod.snd_sub] <;> ring

/- Re-express the square after a simultaneous rotation of the whole packing. -/
def turn (α : ℝ) (q : Square) : Square := { q with θ := q.θ - α }

theorem turned_closed (α : ℝ) (q : Square) (p : Point) :
    (turn α q).closed (frame α p) ↔ q.closed p := by
  simp only [turn, Square.closed, ← frame_add, sub_add_cancel]

theorem turned_inside (α : ℝ) (q : Square) (p : Point) :
    (turn α q).inside (frame α p) ↔ q.inside p := by
  simp only [turn, Square.inside, ← frame_add, sub_add_cancel]

theorem turned_packing {Q : Fin 12 → Square} (P : Packing Q 5) (α : ℝ) :
    Packing (fun i => turn α (Q i)) 5 := by
  constructor
  · intro i p hp
    rw [← frame_inv α p] at hp
    rw [← norm_frame (-α) p]
    exact P.1 i _ ((turned_closed _ _ _).mp hp)
  · intro i j hij p hi hj
    rw [← frame_inv α p] at hi hj
    exact P.2 i j hij _ ((turned_inside _ _ _).mp hi) ((turned_inside _ _ _).mp hj)

def aligned (q : Square) := sin q.θ = 0 ∨ cos q.θ = 0

theorem aligned_frame {q : Square} (h : aligned q) (z : Point) :
    (|(frame q.θ z).1| = |z.1| ∧ |(frame q.θ z).2| = |z.2|) ∨
    (|(frame q.θ z).1| = |z.2| ∧ |(frame q.θ z).2| = |z.1|) := by
  have s := Real.sin_sq_add_cos_sq q.θ
  rcases h with h|h
  · have c : |cos q.θ| = 1 := by nlinarith [sq_abs (cos q.θ), abs_nonneg (cos q.θ)]
    left
    simp [frame, h, abs_mul, c]
  · have c : |sin q.θ| = 1 := by nlinarith [sq_abs (sin q.θ), abs_nonneg (sin q.θ)]
    right
    simp [frame, h, abs_mul, c]

theorem aligned_box {q : Square} (h : aligned q) (p : Point) (f : ℝ → Prop) :
    (f |(frame q.θ p).1 - q.a| ∧ f |(frame q.θ p).2 - q.b|) ↔
    (f |p.1 - (center q).1| ∧ f |p.2 - (center q).2|) := by
  have t := aligned_frame h (p - center q)
  rw [frame_sub, local_center] at t
  simp only [Prod.fst_sub, Prod.snd_sub] at t
  rcases t with ⟨u,v⟩ | ⟨u,v⟩
  · rw [u,v]
  · rw [u,v, and_comm]

theorem aligned_inside {q : Square} (h : aligned q) (p : Point) :
    q.inside p ↔ |p.1 - (center q).1| < 1/2 ∧ |p.2 - (center q).2| < 1/2 :=
  aligned_box h p (· < 1/2)

theorem aligned_closed {q : Square} (h : aligned q) (p : Point) :
    q.closed p ↔ |p.1 - (center q).1| ≤ 1/2 ∧ |p.2 - (center q).2| ≤ 1/2 :=
  aligned_box h p (· ≤ 1/2)

open Filter Topology

theorem inscribed_ball (q : Square) (p : Point) (h : norm2 (p - center q) < 1/4) :
    q.inside p := by
  rw [← norm_frame q.θ, frame_sub, local_center] at h
  simp only [norm2, Prod.fst_sub, Prod.snd_sub] at h
  constructor
  · exact abs_lt_of_sq_lt_sq (by linarith [sq_nonneg ((frame q.θ p).2 - q.b)]) (by norm_num)
  · exact abs_lt_of_sq_lt_sq (by linarith [sq_nonneg ((frame q.θ p).1 - q.a)]) (by norm_num)

/- If centers are too close, their midpoint is interior to both squares. -/
theorem center_separation {Q : Fin 12 → Square} (P : Packing Q 5)
    {i j : Fin 12} (hij : i ≠ j) :
    1 ≤ norm2 (center (Q i) - center (Q j)) := by
  by_contra! h
  let u := center (Q i)
  let v := center (Q j)
  let m : Point := ((u.1 + v.1)/2, (u.2 + v.2)/2)
  have hm : norm2 (m - u) < 1/4 ∧ norm2 (m - v) < 1/4 := by
    change norm2 (u - v) < 1 at h
    simp only [m, norm2, Prod.fst_sub, Prod.snd_sub] at h ⊢
    constructor <;> linarith
  exact P.2 i j hij m (inscribed_ball _ _ hm.1) (inscribed_ball _ _ hm.2)

theorem center_injective {Q : Fin 12 → Square} (P : Packing Q 5) :
    Function.Injective (fun i => center (Q i)) := by
  intro i j e
  by_contra h
  apply P.2 i j h _ (inside_center _)
  change center (Q i) = center (Q j) at e
  rw [e]
  exact inside_center _

theorem shrink_coordinate (x a t : ℝ) (h : |x-a| ≤ 1/2) (ht : 0 < t) (ht' : t < 1) :
    |a + (1-t)*(x-a) - a| < 1/2 := by
  rw [add_sub_cancel_left, abs_mul, abs_of_pos (sub_pos.mpr ht')]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (by linarith)) (by linarith)

/- A closed point of one square cannot be strictly inside a different one.
Move the point a little toward the first center, using openness of the second. -/
theorem closed_avoids_inside {Q : Fin 12 → Square} (P : Packing Q 5)
    {i j : Fin 12} (hij : i ≠ j) {p : Point} (hi : (Q i).closed p) :
    ¬ (Q j).inside p := by
  intro hj
  let q := Q i
  let r := Q j
  let u := frame q.θ p
  let z := fun t : ℝ => frame (-q.θ) (q.a + (1-t)*(u.1-q.a), q.b + (1-t)*(u.2-q.b))
  have z0 : z 0 = p := by
    simp only [z, sub_zero, one_mul, add_sub_cancel, u]
    simpa using frame_inv (-q.θ) p
  have x : ∀ᶠ t in 𝓝 (0:ℝ), |(frame r.θ (z t)).1 - r.a| < 1/2 := by
    apply ContinuousAt.eventually_lt (f := fun t => |(frame r.θ (z t)).1 - r.a|)
      (g := fun _ => 1/2) _ continuousAt_const
    · rw [z0]
      exact hj.1
    · simp only [z, frame]
      fun_prop
  have y : ∀ᶠ t in 𝓝 (0:ℝ), |(frame r.θ (z t)).2 - r.b| < 1/2 := by
    apply ContinuousAt.eventually_lt (f := fun t => |(frame r.θ (z t)).2 - r.b|)
      (g := fun _ => 1/2) _ continuousAt_const
    · rw [z0]
      exact hj.2
    · simp only [z, frame]
      fun_prop
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,ht',hz⟩ := (hpos.and (((eventually_lt_nhds zero_lt_one).and
    (x.and y)).filter_mono nhdsWithin_le_nhds)).exists
  apply P.2 i j hij (z t) _ hz
  change q.inside (z t)
  simp only [Square.inside, z, frame_inv]
  exact ⟨shrink_coordinate _ _ _ hi.1 ht ht', shrink_coordinate _ _ _ hi.2 ht ht'⟩

end
end Twelve.Rigid
end

/-! ## RigidInner -/
section
/- Rigidity of the four inner squares. -/
namespace Twelve.Rigid
noncomputable section
open Real Finset
open scoped Classical

def inners (Q : Fin 12 → Square) : Finset (Fin 12) :=
  univ.filter fun i => (Q i).inner

theorem mem_inners {Q : Fin 12 → Square} {i : Fin 12} :
    i ∈ inners Q ↔ (Q i).inner := by simp [inners]

def dot (x y : Point) := x.1*y.1 + x.2*y.2

def det (x y : Point) := x.1*y.2 - x.2*y.1

theorem dot_det (z x y : Point) :
    dot z x * dot z y + det z x * det z y = norm2 z * dot x y := by
  simp only [dot, det, norm2]
  ring

theorem sq_half {x : ℝ} (h : |x| = 1/2) : x^2 = 1/4 := by
  rw [← sq_abs, h]
  norm_num

theorem half_of_sq {x : ℝ} (h : x^2 = 1/4) : |x| = 1/2 := by
  rw [abs_eq (by norm_num), ← sq_eq_sq_iff_eq_or_eq_neg, h]
  norm_num

structure Posed (Q : Fin 12 → Square) : Prop where
  four : (inners Q).card = 4
  inner : ∀ i, i ∈ inners Q → InnerPose (Q i)
  outer : ∀ i, i ∉ inners Q → OuterPose (Q i)

variable {Q : Fin 12 → Square} {i j k : Fin 12}

theorem inner_norm (H : Posed Q) (hi : i ∈ inners Q) :
    norm2 (center (Q i)) = 1/2 := by
  rw [norm_center, sq_half (H.inner i hi).1, sq_half (H.inner i hi).2]
  norm_num

theorem inner_dot (P : Packing Q 5) (H : Posed Q)
    (hi : i ∈ inners Q) (hj : j ∈ inners Q) (hij : i ≠ j) :
    dot (center (Q i)) (center (Q j)) ≤ 0 := by
  have h := center_separation P hij
  have x := inner_norm H hi
  have y := inner_norm H hj
  simp only [dot, norm2, Prod.fst_sub, Prod.snd_sub] at h x y ⊢
  linarith

/- The other three inner centers lie in a closed half-plane. No two of these
centers can be strictly on the same side of the line through the first center
and the origin, as seen by resolving their dot product in this basis. -/
theorem opposite (P : Packing Q 5) (H : Posed Q) (hk : k ∈ inners Q) :
    ∃ i ∈ (inners Q).erase k, det (center (Q k)) (center (Q i)) = 0 := by
  let d := fun i => det (center (Q k)) (center (Q i))
  have hcard : (univ : Finset Bool).card < ((inners Q).erase k).card := by
    rw [card_erase_of_mem hk, H.four, card_univ, Fintype.card_bool]
    decide
  obtain ⟨i, hi, j, hj, hij, e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := fun i => decide (0 < d i)) (fun _ _ => mem_univ _)
  by_contra! h
  have hi' : d i ≠ 0 := h i hi
  have hj' : d j ≠ 0 := h j hj
  have eq : 0 < d i ↔ 0 < d j := decide_eq_decide.mp e
  have hd : 0 < d i * d j := by
    by_cases a : 0 < d i
    · exact mul_pos a (eq.mp a)
    · exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (le_of_not_gt a) hi')
        (lt_of_le_of_ne (le_of_not_gt (mt eq.mpr a)) hj')
  obtain ⟨nik,mi⟩ := mem_erase.mp hi
  obtain ⟨njk,mj⟩ := mem_erase.mp hj
  have e' := dot_det (center (Q k)) (center (Q i)) (center (Q j))
  rw [inner_norm H hk] at e'
  have hprod := mul_nonneg_of_nonpos_of_nonpos (inner_dot P H hk mi nik.symm)
    (inner_dot P H hk mj njk.symm)
  unfold d at hd
  linarith only [hprod, e', hd, inner_dot P H mi mj hij]

/- Every inner center is parallel or perpendicular to the chosen one. -/
theorem inner_directions (P : Packing Q 5) (H : Posed Q)
    (hk : k ∈ inners Q) (hi : i ∈ inners Q) :
    det (center (Q k)) (center (Q i)) = 0 ∨ dot (center (Q k)) (center (Q i)) = 0 := by
  obtain ⟨j,hj,hdet⟩ := opposite P H hk
  obtain ⟨njk,mj⟩ := mem_erase.mp hj
  by_cases hik : i = k
  · subst i
    left
    simp [det]
    ring
  by_cases hij : i = j
  · exact Or.inl (hij.symm ▸ hdet)
  right
  have hj' : dot (center (Q k)) (center (Q j)) ≠ 0 := by
    intro h0
    have t := dot_det (center (Q k)) (center (Q j)) (center (Q j))
    have e : ∀ z : Point, dot z z = norm2 z := by intro z; simp [dot, norm2, sq]
    rw [e, inner_norm H hk, inner_norm H mj, hdet, h0] at t
    norm_num at t
  have t := dot_det (center (Q k)) (center (Q i)) (center (Q j))
  rw [inner_norm H hk, hdet, mul_zero, add_zero] at t
  have prod := mul_nonneg_of_nonpos_of_nonpos (inner_dot P H hk hi (Ne.symm hik))
    (inner_dot P H hk mj njk.symm)
  apply (mul_eq_zero.mp (show dot (center (Q k)) (center (Q i)) *
      dot (center (Q k)) (center (Q j)) = 0 by
        linarith only [prod,t,inner_dot P H hi mj hij])).resolve_right hj'

def diagonal (z : Point) := |z.1| = 1/2 ∧ |z.2| = 1/2

theorem diagonal_of_direction (u v : Point) (hu : diagonal u) (hv : norm2 v = 1/2)
    (h : det u v = 0 ∨ dot u v = 0) : diagonal v := by
  have e : v.1^2 = v.2^2 := by
    rcases h with d|d
    · have p : (u.1*v.2)^2 = (u.2*v.1)^2 := congrArg (· ^ 2) (sub_eq_zero.mp d)
      rw [mul_pow, mul_pow, sq_half hu.1, sq_half hu.2] at p
      linarith
    · have p : (u.1*v.1)^2 = (-(u.2*v.2))^2 := congrArg (· ^ 2) (eq_neg_of_add_eq_zero_left d)
      rw [neg_sq, mul_pow, mul_pow, sq_half hu.1, sq_half hu.2] at p
      linarith
  unfold norm2 at hv
  exact ⟨half_of_sq (by linarith), half_of_sq (by linarith)⟩

theorem diagonal_centers (P : Packing Q 5) (H : Posed Q)
    (hk : k ∈ inners Q) (h0 : (Q k).θ = 0) :
    ∀ i ∈ inners Q, diagonal (center (Q i)) := by
  have h : diagonal (center (Q k)) := by
    rw [center, h0, neg_zero, frame_zero]
    exact H.inner k hk
  intro i hi
  exact diagonal_of_direction _ _ h (inner_norm H hi) (inner_directions P H hk hi)

/- Once a local diagonal and its global image are both diagonals, the square
is aligned with the coordinate axes. -/
theorem inner_aligned {q : Square} (h : InnerPose q) (d : diagonal (center q)) :
    aligned q := by
  let z := center q
  have x : z.1^2 = 1/4 := sq_half d.1
  have y : z.2^2 = 1/4 := sq_half d.2
  have hx : z.1 * cos q.θ + z.2 * sin q.θ = q.a := congrArg Prod.fst (local_center q)
  have hu : (z.1 * cos q.θ + z.2 * sin q.θ)^2 = 1/4 := hx.symm ▸ sq_half h.1
  have t : 2 * z.1 * z.2 * sin q.θ * cos q.θ = 0 := by
    linear_combination hu - (cos q.θ)^2 * x - (sin q.θ)^2 * y -
      (1/4) * Real.sin_sq_add_cos_sq q.θ
  have nx : z.1 ≠ 0 := by intro hx'; rw [hx'] at x; norm_num at x
  have ny : z.2 ≠ 0 := by intro hy'; rw [hy'] at y; norm_num at y
  simpa [mul_eq_zero, nx, ny, aligned] using t

end
end Twelve.Rigid
end

/-! ## RigidOuter -/
section
/- The inner cells occupy each quadrant next to the origin, forcing all
eight outer squares to line up as well. -/
namespace Twelve.Rigid
noncomputable section
open Real Finset
open scoped Classical

def corners : Finset Point :=
  {(1/2,1/2), (1/2,-(1/2)), (-(1/2),1/2), (-(1/2),-(1/2))}

theorem corner_of_diagonal {z : Point} (h : diagonal z) : z ∈ corners := by
  rcases (abs_eq (by norm_num)).mp h.1 with hx|hx <;>
    rcases (abs_eq (by norm_num)).mp h.2 with hy|hy <;>
    simp [corners, Prod.ext_iff, hx, hy]

theorem card_corners : corners.card ≤ 4 := by
  unfold corners
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (card_insert_le _ _).trans
  simp

variable {Q : Fin 12 → Square}

theorem all_corners (P : Packing Q 5) (H : Posed Q)
    (D : ∀ i ∈ inners Q, diagonal (center (Q i))) :
    (inners Q).image (fun i => center (Q i)) = corners := by
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact corner_of_diagonal (D i hi)
  · rw [card_image_of_injOn (center_injective P).injOn, H.four]
    exact card_corners

theorem half_near {x : ℝ} (hn : x ≠ 0) (hs : |x| < 1) :
    ∃ a : ℝ, |a| = 1/2 ∧ |x-a| < 1/2 := by
  rw [abs_lt] at hs
  rcases lt_or_gt_of_ne hn with hn|hn
  · refine ⟨-(1/2), by norm_num, ?_⟩
    rw [abs_lt]
    constructor <;> linarith
  · refine ⟨1/2, by norm_num, ?_⟩
    rw [abs_lt]
    constructor <;> linarith

/- All off-axis points of the unit circle are interior to inner squares. -/
theorem off_axis_covered (P : Packing Q 5) (H : Posed Q)
    (D : ∀ i ∈ inners Q, diagonal (center (Q i)))
    {z : Point} (h : norm2 z = 1) (hx : z.1 ≠ 0) (hy : z.2 ≠ 0) :
    ∃ i ∈ inners Q, (Q i).inside z := by
  unfold norm2 at h
  obtain ⟨a, ha, za⟩ := half_near hx (abs_lt_of_sq_lt_sq
    (by linarith [sq_pos_iff.mpr hy]) zero_le_one)
  obtain ⟨b, hb, zb⟩ := half_near hy (abs_lt_of_sq_lt_sq
    (by linarith [sq_pos_iff.mpr hx]) zero_le_one)
  have hab : (a,b) ∈ corners := corner_of_diagonal ⟨ha,hb⟩
  rw [← all_corners P H D] at hab
  obtain ⟨i,hi,he⟩ := mem_image.mp hab
  refine ⟨i,hi,?_⟩
  rw [aligned_inside (inner_aligned (H.inner i hi) (D i hi)), he]
  exact ⟨za,zb⟩

theorem near_coordinate {x : ℝ} (hx : |x| = 3/2) :
    ∃ a : ℝ, a^2 = 1 ∧ |a-x| ≤ 1/2 := by
  rcases (abs_eq (by norm_num)).mp hx with e|e
  · exact ⟨1, by norm_num, by rw [e]; norm_num⟩
  · exact ⟨-1, by norm_num, by rw [e]; norm_num⟩

/- The nearest vertex lies on the unit circle, on a local coordinate axis. -/
theorem near_vertex {q : Square} (h : OuterPose q) :
    ∃ u : Point, q.closed (frame (-q.θ) u) ∧ norm2 u = 1 ∧ (u.1 = 0 ∨ u.2 = 0) := by
  rcases h with ⟨ha,hb⟩|⟨hb,ha⟩
  · obtain ⟨a, hsq, hnear⟩ := near_coordinate ha
    refine ⟨(a,0), ?_, by simp [norm2, hsq], Or.inr rfl⟩
    simpa [Square.closed, frame_inv, hb] using hnear
  · obtain ⟨b, hsq, hnear⟩ := near_coordinate hb
    refine ⟨(0,b), ?_, by simp [norm2, hsq], Or.inl rfl⟩
    simpa [Square.closed, frame_inv, ha] using hnear

theorem axis_to_axis {q : Square} {u : Point} (hu : norm2 u = 1)
    (a : u.1 = 0 ∨ u.2 = 0)
    (b : (frame (-q.θ) u).1 = 0 ∨ (frame (-q.θ) u).2 = 0) : aligned q := by
  rcases a with e|e
  · have ne : u.2 ≠ 0 := by intro h; simp [norm2, e, h] at hu
    simpa [frame, e, ne, mul_eq_zero, aligned] using b
  · have ne : u.1 ≠ 0 := by intro h; simp [norm2, e, h] at hu
    simpa [frame, e, ne, mul_eq_zero, aligned, or_comm] using b

theorem all_aligned (P : Packing Q 5) (H : Posed Q)
    (D : ∀ i ∈ inners Q, diagonal (center (Q i))) (i : Fin 12) :
    aligned (Q i) := by
  by_cases hi : i ∈ inners Q
  · exact inner_aligned (H.inner i hi) (D i hi)
  obtain ⟨u,hc,hu,a⟩ := near_vertex (H.outer i hi)
  apply axis_to_axis hu a
  by_contra! h
  obtain ⟨j,hj,hz⟩ := off_axis_covered P H D
    ((norm_frame (-(Q i).θ) u).trans hu) h.1 h.2
  have hij : i ≠ j := by intro he; exact hi (he.symm ▸ hj)
  exact closed_avoids_inside P hij hc hz

end
end Twelve.Rigid
end

/-! ## Rigidity -/
section
/- Uniqueness up to a simultaneous rotation and a relabeling of the squares. -/
namespace Twelve
noncomputable section
open Real Finset
open scoped Classical
namespace Rigid

def cell (z : Point) :=
  (|z.1| = 1/2 ∧ |z.2| = 1/2) ∨
  (|z.1| = 3/2 ∧ |z.2| = 1/2) ∨
  (|z.1| = 1/2 ∧ |z.2| = 3/2)

theorem center_cell {q : Square} (h : aligned q) (hp : InnerPose q ∨ OuterPose q) :
    cell (center q) := by
  have r := aligned_frame h (center q)
  rw [local_center] at r
  rcases r with ⟨a,b⟩|⟨a,b⟩
  · unfold cell
    rw [← a, ← b]
    rcases hp with hi|ho|hv
    · exact Or.inl hi
    · exact Or.inr (Or.inl ho)
    · exact Or.inr (Or.inr hv.symm)
  · unfold cell
    rw [← a, ← b]
    rcases hp with hi|ho|hv
    · exact Or.inl hi.symm
    · exact Or.inr (Or.inr ho.symm)
    · exact Or.inr (Or.inl hv)

/- Lookup in the explicit twelve-element list from Geometry. -/
theorem cross_cell {z : Point} (h : cell z) : ∃ i, center (cross i) = z := by
  rcases h with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩ <;>
    rcases (abs_eq (by norm_num)).mp x with hx|hx <;>
    rcases (abs_eq (by norm_num)).mp y with hy|hy
  · have h : grid 8 = (1,1) := rfl
    exact ⟨8, by ext <;> norm_num [center, frame, cross, h, hx, hy]⟩
  · have h : grid 7 = (1,-1) := rfl
    exact ⟨7, by ext <;> norm_num [center, frame, cross, h, hx, hy]⟩
  · have h : grid 4 = (-1,1) := rfl
    exact ⟨4, by ext <;> norm_num [center, frame, cross, h, hx, hy]⟩
  · have h : grid 3 = (-1,-1) := rfl
    exact ⟨3, by ext <;> norm_num [center, frame, cross, h, hx, hy]⟩
  · have h : grid 11 = (3,1) := rfl
    exact ⟨11, by ext <;> norm_num [center, frame, cross, h, hx, hy]⟩
  · have h : grid 10 = (3,-1) := rfl
    exact ⟨10, by ext <;> norm_num [center, frame, cross, h, hx, hy]⟩
  · have h : grid 1 = (-3,1) := rfl
    exact ⟨1, by ext <;> norm_num [center, frame, cross, h, hx, hy]⟩
  · have h : grid 0 = (-3,-1) := rfl
    exact ⟨0, by ext <;> norm_num [center, frame, cross, h, hx, hy]⟩
  · have h : grid 9 = (1,3) := rfl
    exact ⟨9, by ext <;> norm_num [center, frame, cross, h, hx, hy]⟩
  · have h : grid 6 = (1,-3) := rfl
    exact ⟨6, by ext <;> norm_num [center, frame, cross, h, hx, hy]⟩
  · have h : grid 5 = (-1,3) := rfl
    exact ⟨5, by ext <;> norm_num [center, frame, cross, h, hx, hy]⟩
  · have h : grid 2 = (-1,-3) := rfl
    exact ⟨2, by ext <;> norm_num [center, frame, cross, h, hx, hy]⟩

theorem cross_aligned (i : Fin 12) : aligned (cross i) := Or.inl Real.sin_zero

theorem normalized {Q : Fin 12 → Square} (P : Packing Q 5) (H : Posed Q)
    {k : Fin 12} (hk : k ∈ inners Q) (h0 : (Q k).θ = 0) :
    ∃ σ : Equiv.Perm (Fin 12), ∀ i z,
      ((Q i).closed z ↔ (cross (σ i)).closed z) ∧
      ((Q i).inside z ↔ (cross (σ i)).inside z) := by
  have A := all_aligned P H (diagonal_centers P H hk h0)
  have lookup (i : Fin 12) : ∃ j, center (cross j) = center (Q i) := by
    apply cross_cell
    apply center_cell (A i)
    by_cases hi : i ∈ inners Q
    · exact Or.inl (H.inner i hi)
    · exact Or.inr (H.outer i hi)
  let f := fun i => Classical.choose (lookup i)
  have e (i : Fin 12) : center (cross (f i)) = center (Q i) :=
    Classical.choose_spec (lookup i)
  have finj : Function.Injective f := by
    intro i j he
    apply center_injective P
    change center (Q i) = center (Q j)
    rw [← e i, ← e j, he]
  refine ⟨Equiv.ofBijective f finj.bijective_of_finite, ?_⟩
  intro i z
  change ((Q i).closed z ↔ (cross (f i)).closed z) ∧
    ((Q i).inside z ↔ (cross (f i)).inside z)
  rw [aligned_closed (A i), aligned_closed (cross_aligned _),
      aligned_inside (A i), aligned_inside (cross_aligned _), e]
  exact ⟨Iff.rfl, Iff.rfl⟩

end Rigid

open Rigid

/- Strong form, matching both the closed tiles and their interiors. -/
theorem rigidity_both {Q : Fin 12 → Square} (P : Packing Q 5)
    (hc : nInner Q = 4 ∧ ∀ i, ((Q i).inner → InnerPose (Q i)) ∧
      (¬(Q i).inner → OuterPose (Q i))) :
    ∃ θ : ℝ, ∃ σ : Equiv.Perm (Fin 12), ∀ i z,
      ((Q i).closed z ↔ (cross (σ i)).closed (frame θ z)) ∧
      ((Q i).inside z ↔ (cross (σ i)).inside (frame θ z)) := by
  have H : Posed Q := ⟨hc.1, fun i hi => (hc.2 i).1 (mem_inners.mp hi),
    fun i hi => (hc.2 i).2 (mt mem_inners.mpr hi)⟩
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (inners Q).card by rw [H.four]; decide)
  let θ := (Q k).θ
  let R := fun i => turn θ (Q i)
  have HR : Posed R := ⟨H.four, H.inner, H.outer⟩
  have h0 : (R k).θ = 0 := sub_self _
  obtain ⟨σ, hσ⟩ := normalized (turned_packing P θ) HR hk h0
  refine ⟨θ, σ, fun i z => ?_⟩
  exact ⟨(turned_closed _ _ _).symm.trans (hσ i (frame θ z)).1,
    (turned_inside _ _ _).symm.trans (hσ i (frame θ z)).2⟩

/- The equality cases for the single-square estimates leave just the cross,
with its labels and its overall angle free. -/
theorem rigidity {Q : Fin 12 → Square} (P : Packing Q 5)
    (hc : nInner Q = 4 ∧ ∀ i, ((Q i).inner → InnerPose (Q i)) ∧
      (¬(Q i).inner → OuterPose (Q i))) :
    ∃ θ : ℝ, ∃ σ : Equiv.Perm (Fin 12), ∀ i z,
      (Q i).closed z ↔ (cross (σ i)).closed (frame θ z) := by
  obtain ⟨θ,σ,h⟩ := rigidity_both P hc
  exact ⟨θ,σ,fun i z => (h i z).1⟩

theorem rigidity_of_bounds (B : Bounds) {Q : Fin 12 → Square} (P : Packing Q 5) :
    ∃ θ : ℝ, ∃ σ : Equiv.Perm (Fin 12), ∀ i z,
      (Q i).closed z ↔ (cross (σ i)).closed (frame θ z) :=
  rigidity P (classified B P)

end
end Twelve
end

/-! ## SlideMono -/
section
/- Under a horizontal translation to the right, a square starting at
x ≥ 9/10 cannot gain any points on a circle of radius at most 1.32.
These circles contain the entire support of the second charge. -/
namespace Twelve.Slide
noncomputable section
open Real MeasureTheory Set Charge
open scoped Classical

def Compares (u v : Square) : Prop :=
  ∀ r : ℝ, 0 ≤ r → r ≤ 132/100 → angular u r ≤ angular v r

theorem compares (x X y : ℝ) (hx : 9/10 ≤ x) (hxX : x ≤ X) :
    Compares (xy X y) (xy x y) := by
  intro r hr hu
  apply intervalIntegral.integral_mono (by positivity : (0:ℝ) ≤ 2*π)
    (onRay_int _ _ _ _) (onRay_int _ _ _ _)
  intro t
  have subset : (xy X y).inside (ray r t) → (xy x y).inside (ray r t) := by
    simp only [Square.inside, xy, frame, ray, cos_zero, sin_zero, mul_one, mul_zero,
      add_zero, sub_zero, abs_lt]
    rintro ⟨⟨hx₁,_⟩,hy⟩
    have hcos := mul_le_mul_of_nonneg_left (cos_le_one t) hr
    exact ⟨⟨by linarith, by linarith⟩, hy⟩
  by_cases h : (xy X y).inside (ray r t)
  · simp [onRay, h, subset h]
  · by_cases h' : (xy x y).inside (ray r t) <;> simp [onRay, h, h']

def Weak (u v : Square) (c : Charge) : Prop := c.score u ≤ c.score v

variable {u v : Square}

lemma Weak.arc_mono (h : Compares u v) (r : ℝ) (hr : 0 < r) (hu : r ≤ 132/100) :
    Weak u v (arc r hr) :=
  h r hr.le hu

lemma band_integral (q : Square) (l r : ℝ) (hl : 0 ≤ l) (hr : l ≤ r) :
    disk q r - disk q l = ∫ t in l..r, t * angular q t := by
  unfold disk
  rw [← intervalIntegral.integral_add_adjacent_intervals (ang_int q le_rfl hl)
    (ang_int q hl hr), add_sub_cancel_left]

lemma Weak.band_mono (h : Compares u v) (l r : ℝ) (hl : 0 ≤ l) (hr : l ≤ r)
    (hu : r ≤ 132/100) : Weak u v (band l r hl hr) := by
  change disk u r - disk u l ≤ disk v r - disk v l
  rw [band_integral u l r hl hr, band_integral v l r hl hr]
  apply intervalIntegral.integral_mono_on hr (ang_int u hl hr) (ang_int v hl hr)
  intro t ht
  have ht' := hl.trans ht.1
  exact mul_le_mul_of_nonneg_left (h t ht' (ht.2.trans hu)) ht'

lemma Weak.sum {c d : Charge} (hc : Weak u v c) (hd : Weak u v d) :
    Weak u v (Charge.add c d) :=
  add_le_add hc hd

lemma Weak.scaled (w : ℝ) (hw : 0 ≤ w) {c : Charge} (hc : Weak u v c) :
    Weak u v (scale w hw c) :=
  mul_le_mul_of_nonneg_left hc hw

/- Keep the contribution of the r=1.24 circle explicit. -/
def gain (u v : Square) : ℝ :=
  (1244173606/10000000000) * (angular v (124/100) - angular u (124/100))

def Better (u v : Square) (c : Charge) : Prop :=
  c.score u + gain u v ≤ c.score v

lemma Better.left {c d : Charge} (hc : Better u v c) (hd : Weak u v d) :
    Better u v (Charge.add c d) := by
  change c.score u + d.score u + gain u v ≤ c.score v + d.score v
  rw [add_right_comm]
  exact add_le_add hc hd

lemma Better.right {c d : Charge} (hd : Better u v d) (hc : Weak u v c) :
    Better u v (Charge.add c d) := by
  change c.score u + d.score u + gain u v ≤ c.score v + d.score v
  rw [add_assoc]
  exact add_le_add hc hd

theorem price_gain (h : Compares u v) : Better u v priceB := by
  unfold priceB
  apply Better.left
  apply Better.left
  apply Better.right
  apply Better.left
  · simp only [Better, gain, scale, arc]
    exact le_of_eq (by ring)
  all_goals
    repeat' first | apply Weak.sum | apply Weak.scaled | apply Weak.arc_mono h |
      apply Weak.band_mono h | norm_num

end
end Twelve.Slide

namespace Twelve
open Slide

theorem slide_score (x X y : ℝ) (hx : 9/10 ≤ x) (hxX : x ≤ X) :
    priceB.score (xy X y) ≤ priceB.score (xy x y) := by
  have h := compares x X y hx hxX
  have g : 0 ≤ gain (xy X y) (xy x y) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr (h _ (by norm_num) (by norm_num)))
  exact (le_add_of_nonneg_right g).trans (price_gain h)

end Twelve
end

/-! ## InnerCorners -/
section
/- Signed quadrant contributions for closed disks and circular arcs. -/
namespace Twelve.Inner
open Real
noncomputable section

lemma signed_left_neg (k : ℝ → ℝ → ℝ) (a b : ℝ) :
    signedK k (-a) b = -signedK k a b := by
  simp only [signedK, neg_neg]
  ring

lemma signed_right_neg (k : ℝ → ℝ → ℝ) (a b : ℝ) :
    signedK k a (-b) = -signedK k a b := by
  simp only [signedK, neg_neg]
  ring

lemma signed_flip {k : ℝ → ℝ → ℝ} (h : ∀ a b, k a b = k b a) (a b : ℝ) :
    signedK k a b = signedK k b a := by
  rw [signedK, signedK, h a b, h (-a) b, h a (-b), h (-a) (-b)]
  ring

lemma disk_signed_pos {r a b : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    signedK (diskK r) a b = diskK r a b := by
  rw [← (radial_signed hr.le a b).eq, ← diskK_formula hr.le]
  exact cong_open hr.le fun t ht => by rw [signed_pos ht.1 ha hb]

lemma cap_inside {r a b : ℝ} (hr : 0 < r) (h : a ^ 2 + b ^ 2 ≤ r ^ 2) :
    signedK (cap r) a b = 0 := by
  have aux (x y : ℝ) (hs : x ^ 2 + y ^ 2 ≤ r ^ 2) : cap r x y = 0 := by
    rcases le_total x 0 with hx|hx
    · exact cap_neg_left hr hx y
    rcases le_total y 0 with hy|hy
    · exact cap_neg_right hr x hy
    exact max_eq_right ((cap_switch hx hy hr).2 hs)
  unfold signedK
  rw [aux a b h, aux (-a) b (by simpa), aux a (-b) (by simpa), aux (-a) (-b) (by simpa)]
  ring

lemma disk_inside {r a b : ℝ} (hr : 0 < r) (h : a ^ 2 + b ^ 2 ≤ r ^ 2) :
    signedK (diskK r) a b = a * b := by
  have aux (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x ^ 2 + y ^ 2 ≤ r ^ 2) :
      signedK (diskK r) x y = x * y := by
    rw [disk_signed_pos hr hx hy, diskK, ite_eq_left ⟨hx, hy⟩, ite_eq_left hs]
  have aux' (x y : ℝ) (hx : 0 ≤ x) (hs : x ^ 2 + y ^ 2 ≤ r ^ 2) :
      signedK (diskK r) x y = x * y := by
    rcases le_total 0 y with hy|hy
    · exact aux x y hx hy hs
    have ht := aux x (-y) hx (neg_nonneg.mpr hy) (by simpa)
    rw [signed_right_neg, mul_neg, neg_inj] at ht
    exact ht
  rcases le_total 0 a with ha|ha
  · exact aux' a b ha h
  have ht := aux' (-a) b (neg_nonneg.mpr ha) (by simpa)
  rw [signed_left_neg, neg_mul, neg_inj] at ht
  exact ht

lemma cap_outside {r a b : ℝ} (hr : 0 < r) (ha : 0 < a) (hb : 0 < b)
    (h : r ^ 2 < a ^ 2 + b ^ 2) :
    signedK (cap r) a b = arcsin (a / r) + arcsin (b / r) - π / 2 := by
  rw [signed_pos hr ha.le hb.le, cap, max_eq_left ((cap_switch ha.le hb.le hr).1 h.le),
    width_pos_arg hr ha.le, width_pos_arg hr hb.le]

lemma disk_outside {r a b : ℝ} (hr : 0 < r) (ha : 0 < a) (hb : 0 < b)
    (h : r ^ 2 < a ^ 2 + b ^ 2) :
    signedK (diskK r) a b = primitive a r + primitive b r - r ^ 2 * π / 4 := by
  rw [disk_signed_pos hr ha.le hb.le, diskK, ite_eq_left ⟨ha.le, hb.le⟩, ite_eq_right h.not_ge]
  ring

lemma cap_right {r a : ℝ} (hr : 0 < r) (ha : r ≤ a) (b : ℝ) :
    signedK (cap r) a b = arcsin (b / r) := by
  have aux (x : ℝ) (hx : 0 ≤ x) : signedK (cap r) a x = arcsin (x / r) := by
    have h := (cap_switch (hr.le.trans ha) hx hr).1 (by nlinarith [sq_nonneg x])
    rw [signed_pos hr (hr.le.trans ha) hx, cap, max_eq_left h,
      width_pos_arg hr (hr.le.trans ha), width_pos_arg hr hx,
      arcsin_of_one_le ((one_le_div hr).mpr ha)]
    ring
  rcases le_total 0 b with hb|hb
  · exact aux b hb
  have h := aux (-b) (neg_nonneg.mpr hb)
  rw [signed_right_neg, neg_div, arcsin_neg, neg_inj] at h
  exact h

lemma disk_right {r a : ℝ} (hr : 0 < r) (ha : r ≤ a) (b : ℝ) :
    signedK (diskK r) a b = primitive b r := by
  have aux (x : ℝ) (hx : 0 ≤ x) : signedK (diskK r) a x = primitive x r := by
    rw [← (radial_signed hr.le a x).eq, ← primitive_integral hx hr.le]
    exact cong_open hr.le fun t ht => by
      rw [cap_right ht.1 (ht.2.le.trans ha), width_pos_arg ht.1 hx]
  rcases le_total 0 b with hb|hb
  · exact aux b hb
  have h := aux (-b) (neg_nonneg.mpr hb)
  rw [signed_right_neg, primitive, neg_div, arcsin_neg, neg_sq] at h
  unfold primitive
  linarith

lemma cap_top {r b : ℝ} (hr : 0 < r) (hb : r ≤ b) (a : ℝ) :
    signedK (cap r) a b = arcsin (a / r) := by
  rw [signed_flip (k := cap r) (by intros; unfold cap; rw [add_comm]), cap_right hr hb]

lemma disk_top {r b : ℝ} (hr : 0 < r) (hb : r ≤ b) (a : ℝ) :
    signedK (diskK r) a b = primitive a r := by
  have hs (x y : ℝ) : diskK r x y = diskK r y x := by
    rw [← diskK_formula hr.le, ← diskK_formula hr.le]
    exact cong_open hr.le fun t _ => by unfold cap; rw [add_comm]
  rw [signed_flip hs, disk_right hr hb]

end
end Twelve.Inner
end

/-! ## SlideStrict -/
section
/- Strict decrease near T from the positive coefficient at radius 1.24. -/
namespace Twelve.Slide
open Real _root_.Twelve.Inner
noncomputable section

/- In this range the arc only touches the lower and left edges. -/
lemma arc_value {x : ℝ} (hx : 7/5 ≤ x) (hx' : x ≤ 3/2) :
    angular (xy x (1/2)) (124/100) = π/2 - arcsin ((x-1/2)/(124/100)) := by
  have hr : (0:ℝ) < 124/100 := by norm_num
  have ha : 124/100 ≤ x+1/2 := by linarith
  have hb : 0 < x-1/2 := by linarith
  have hc : (x-1/2)^2 + (0:ℝ)^2 ≤ (124/100)^2 := by
    nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hx')]
  have hd : (124/100)^2 < (x-1/2)^2 + (1:ℝ)^2 := by nlinarith
  rw [angular_formula _ hr]
  simp only [diff4, xy, show (1:ℝ)/2 + 1/2 = 1 by norm_num, sub_self]
  rw [cap_right hr ha, cap_inside hr hc, cap_outside hr hb zero_lt_one hd,
    cap_right hr ha, zero_div, arcsin_zero]
  ring

lemma arc_strict {x : ℝ} (hx : 9/10 ≤ x) (hlt : x < 3/2) :
    angular T (124/100) < angular (xy x (1/2)) (124/100) := by
  let z := max x (7/5)
  have hz : 7/5 ≤ z := le_max_right _ _
  have hxz : x ≤ z := le_max_left _ _
  have hz' : z < 3/2 := max_lt hlt (by norm_num)
  apply lt_of_lt_of_le _ (compares x z (1/2) hx hxz (124/100) (by norm_num) (by norm_num))
  change angular (xy (3/2) (1/2)) _ < _
  rw [arc_value (by norm_num) le_rfl, arc_value hz hz'.le]
  apply sub_lt_sub_left
  apply Real.arcsin_lt_arcsin
  · linarith
  · linarith
  · norm_num

end
end Twelve.Slide

namespace Twelve
open Slide

theorem slide_strict (x : ℝ) (hx : 9/10 ≤ x) (hlt : x < 3/2) :
    priceB.score T < priceB.score (xy x (1/2)) := by
  have h : Compares T (xy x (1/2)) := compares x (3/2) (1/2) hx hlt.le
  have g : 0 < gain T (xy x (1/2)) :=
    mul_pos (by norm_num) (sub_pos.mpr (arc_strict hx hlt))
  exact (lt_add_of_pos_right _ g).trans_le (price_gain h)

end Twelve
end

/-! ## GlobalReduction -/
section
/- Reduce the second charge test to a compact central computation and
a one-dimensional test along the circle of tight containment. -/
namespace Twelve
noncomputable section
open Real

def CoreTest (x y : ℝ) : Prop :=
  (x^2+y^2 ≤ 1 → priceB.score P ≤ priceB.score (xy x y) ∧
    (priceB.score (xy x y) = priceB.score P → xy x y = P)) ∧
  (1 < x^2+y^2 → x < 9/10 → priceB.score T < priceB.score (xy x y))

def EdgeTest (y : ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → (x+1/2)^2+(y+1/2)^2 = 5 →
    priceB.score T ≤ priceB.score (xy x y) ∧
    (priceB.score (xy x y) = priceB.score T → xy x y = T)

namespace Slide

lemma y_bound {x y : ℝ} (h : zone x y) : y ≤ 109/100 := by
  by_contra! hn
  linarith only [h.2.1, h.2.2, hn, sq_nonneg (x - 109/100), sq_nonneg (y - 109/100)]

lemma push_to_edge {x y : ℝ} (h : zone x y) :
    ∃ X : ℝ, x ≤ X ∧ (X+1/2)^2 + (y+1/2)^2 = 5 := by
  have hx : (x+1/2)^2 ≤ 5 - (y+1/2)^2 := by linarith only [h.2.2]
  have hp := (sq_nonneg _).trans hx
  refine ⟨√(5 - (y+1/2)^2) - 1/2, ?_, ?_⟩
  · exact le_sub_iff_add_le.mpr ((le_abs_self _).trans (Real.abs_le_sqrt hx))
  · rw [sub_add_cancel, Real.sq_sqrt hp, sub_add_cancel]

/- Equality at the edge forces the height to be 1/2. At that height,
any approach to the edge from the left strictly loses angular charge. -/
lemma from_edge {x y : ℝ} (hz : zone x y) (hx : 9/10 ≤ x) (he : EdgeTest y) :
    priceB.score T ≤ priceB.score (xy x y) ∧
    (priceB.score (xy x y) = priceB.score T → xy x y = T) := by
  obtain ⟨X,hxX,hX⟩ := push_to_edge hz
  obtain ⟨hle,heq⟩ := he X ((hz.1.trans hz.2.1).trans hxX) hX
  have hslide := slide_score x X y hx hxX
  refine ⟨hle.trans hslide, ?_⟩
  intro h
  have e := heq (le_antisymm (hslide.trans_eq h) hle)
  rcases hxX.eq_or_lt with hsame|hlt
  · rw [hsame, e]
  · have ex : X = 3/2 := congrArg Square.a e
    have ey : y = 1/2 := congrArg Square.b e
    rw [ex] at hlt
    rw [ey] at h
    exact ((slide_strict x hx hlt).ne h.symm).elim

end Slide

theorem testsB (hc : ∀ x y, zone x y → CoreTest x y)
    (he : ∀ y, 0 ≤ y → y ≤ 109/100 → EdgeTest y) :
    CentralTest ∧ OuterTest := by
  refine ⟨fun x y hz => (hc x y hz).1, ?_⟩
  intro x y hz ho
  rcases lt_or_ge x (9/10) with hx|hx
  · have h := (hc x y hz).2 ho hx
    exact ⟨h.le, fun e => (h.ne e.symm).elim⟩
  · exact Slide.from_edge hz hx (he y hz.1 (Slide.y_bound hz))

end
end Twelve
end

/-! ## InnerScore -/
section
/- The charge as a linear combination of four families of radial data. -/
namespace Twelve.Inner
open Real
noncomputable section
set_option maxHeartbeats 2500000

structure Block where
  sa : ℝ → ℝ
  la : ℝ → ℝ
  sd : ℝ → ℝ
  ld : ℝ → ℝ

def Block.plus (p q : Block) : Block :=
  ⟨fun r => p.sa r + q.sa r, fun r => p.la r + q.la r,
   fun r => p.sd r + q.sd r, fun r => p.ld r + q.ld r⟩

def weighted (p : Block) : ℝ :=
  ((((wt57 * p.sa (57/100) +
  (361436280/10000000000) * p.sa (58/100)) +
  ((163219433/10000000000) * p.sa (70/100) +
  (1244173606/10000000000) * p.la (124/100))) +
  (((66099880/10000000000) * p.la (125/100) +
  wt127 * p.la (127/100)) +
  ((269370551/10000000000) * p.la (128/100) +
  ((349325112/10000000000) * p.la (132/100) +
  (3738938098/10000000000) * p.sd (18/100))))) +
  ((((76935855/10000000000) * p.sd (95/100) +
  (191269751/10000000000) * p.sd (97/100)) +
  ((-239953142/10000000000) * p.sd (98/100) +
  (32624977/10000000000) * p.sd (99/100))) +
  (((-265679889/10000000000) * p.ld (105/100) +
  (300520443/10000000000) * p.ld (110/100)) +
  ((-144343689/10000000000) * p.ld (112/100) +
  ((-8279523065/10000000000) * p.ld (113/100) +
  (13368422375/10000000000) * p.ld (114/100))))))

def dataAt (q : Square) : Block := ⟨angular q, angular q, disk q, disk q⟩

lemma score_eq (q : Square) : priceB.score q = weighted (dataAt q) := by
  have hp : 0 < wt57 := by linarith only [wt57_box.1]
  have hq : 0 < wt127 := by linarith only [wt127_box.1]
  have hz : disk q (0/100) = 0 := by simp [disk]
  simp only [priceB, Charge.add, Charge.scale, Charge.arc, Charge.band, abs_of_pos hp,
    abs_of_pos hq, hz, weighted, dataAt]
  ring

lemma weighted_plus (p q : Block) : weighted (p.plus q) = weighted p + weighted q := by
  simp only [weighted, Block.plus]
  ring

lemma weighted_congr {p q : Block}
    (hsa : ∀ r : ℝ, 18/100 ≤ r → r ≤ 99/100 → p.sa r = q.sa r)
    (hla : ∀ r : ℝ, 105/100 ≤ r → r ≤ 132/100 → p.la r = q.la r)
    (hsd : ∀ r : ℝ, 18/100 ≤ r → r ≤ 99/100 → p.sd r = q.sd r)
    (hld : ∀ r : ℝ, 105/100 ≤ r → r ≤ 132/100 → p.ld r = q.ld r) :
    weighted p = weighted q := by
  unfold weighted
  rw [hsa (57/100) (by norm_num) (by norm_num),
    hsa (58/100) (by norm_num) (by norm_num),
    hsa (70/100) (by norm_num) (by norm_num),
    hla (124/100) (by norm_num) (by norm_num),
    hla (125/100) (by norm_num) (by norm_num),
    hla (127/100) (by norm_num) (by norm_num),
    hla (128/100) (by norm_num) (by norm_num),
    hla (132/100) (by norm_num) (by norm_num),
    hsd (18/100) (by norm_num) (by norm_num),
    hsd (95/100) (by norm_num) (by norm_num),
    hsd (97/100) (by norm_num) (by norm_num),
    hsd (98/100) (by norm_num) (by norm_num),
    hsd (99/100) (by norm_num) (by norm_num),
    hld (105/100) (by norm_num) (by norm_num),
    hld (110/100) (by norm_num) (by norm_num),
    hld (112/100) (by norm_num) (by norm_num),
    hld (113/100) (by norm_num) (by norm_num),
    hld (114/100) (by norm_num) (by norm_num)]

lemma weighted_deriv {t : ℝ} {f : ℝ → Block} {g : Block}
    (hsa : ∀ r : ℝ, 18/100 ≤ r → r ≤ 99/100 → HasDerivAt (fun u => (f u).sa r) (g.sa r) t)
    (hla : ∀ r : ℝ, 105/100 ≤ r → r ≤ 132/100 → HasDerivAt (fun u => (f u).la r) (g.la r) t)
    (hsd : ∀ r : ℝ, 18/100 ≤ r → r ≤ 99/100 → HasDerivAt (fun u => (f u).sd r) (g.sd r) t)
    (hld : ∀ r : ℝ, 105/100 ≤ r → r ≤ 132/100 → HasDerivAt (fun u => (f u).ld r) (g.ld r) t) :
    HasDerivAt (fun u => weighted (f u)) (weighted g) t := by
  unfold weighted
  repeat' first
    | apply HasDerivAt.add | apply HasDerivAt.const_mul
    | apply hsa | apply hla | apply hsd | apply hld | norm_num

end
end Twelve.Inner
end

/-! ## InnerSplit -/
section
/- On the central box each corner stays in a fixed geometric regime.
Only the area contributions have a mixed term. -/
namespace Twelve.Inner
open Real
noncomputable section
set_option maxHeartbeats 1200000

def shifted (u v : ℝ) := xy (1/2 + u) (1/2 + v)

lemma shifted_diff (k : ℝ → ℝ → ℝ) (u v : ℝ) :
    diff4 k (shifted u v).a (shifted u v).b =
      k (1 + u) (1 + v) + k u v - k u (1 + v) - k (1 + u) v := by
  simp only [diff4, shifted, xy]
  rw [show 1/2 + u + 1/2 = 1 + u by ring, show 1/2 + v + 1/2 = 1 + v by ring,
    show 1/2 + u - 1/2 = u by ring, show 1/2 + v - 1/2 = v by ring]

variable {u v r : ℝ}

lemma small_square (hu : |u| ≤ 1/200) (hr : 18/100 ≤ r) :
    u ^ 2 < r ^ 2 := by
  obtain ⟨hl,hg⟩ := abs_le.mp hu
  nlinarith

lemma large_square (hu : |u| ≤ 1/200) (hr : 105/100 ≤ r) :
    (1 + u) ^ 2 < r ^ 2 := by
  obtain ⟨hl,hg⟩ := abs_le.mp hu
  nlinarith

lemma origin_in (hu : |u| ≤ 1/200) (hv : |v| ≤ 1/200) (hr : 18/100 ≤ r) :
    u ^ 2 + v ^ 2 ≤ r ^ 2 := by
  obtain ⟨hl,hg⟩ := abs_le.mp hu
  obtain ⟨kl,kg⟩ := abs_le.mp hv
  nlinarith

lemma side_in (hu : |u| ≤ 1/200) (hv : |v| ≤ 1/200) (hr : 105/100 ≤ r) :
    (1 + u) ^ 2 + v ^ 2 ≤ r ^ 2 := by
  obtain ⟨hl,hg⟩ := abs_le.mp hu
  obtain ⟨kl,kg⟩ := abs_le.mp hv
  nlinarith

lemma far_out (hu : |u| ≤ 1/200) (hv : |v| ≤ 1/200)
    (hr : 105/100 ≤ r) (hr' : r ≤ 132/100) :
    r ^ 2 < (1 + u) ^ 2 + (1 + v) ^ 2 := by
  obtain ⟨hl,hg⟩ := abs_le.mp hu
  obtain ⟨kl,kg⟩ := abs_le.mp hv
  nlinarith

lemma small_formula (hu : |u| ≤ 1/200) (hv : |v| ≤ 1/200)
    (hr : 18/100 ≤ r) (hr' : r ≤ 99/100) :
    angular (shifted u v) r = π/2 - arcsin (u/r) - arcsin (v/r) ∧
    disk (shifted u v) r = r ^ 2 * π / 4 - primitive u r - primitive v r + u * v := by
  have hp : 0 < r := by linarith
  have ha : r ≤ 1 + u := by linarith [(abs_le.mp hu).1]
  have hb : r ≤ 1 + v := by linarith [(abs_le.mp hv).1]
  have hc := origin_in hu hv hr
  constructor
  · rw [angular_formula _ hp, shifted_diff, cap_right hp ha, cap_inside hp hc,
      cap_top hp hb, cap_right hp ha, arcsin_of_one_le ((one_le_div hp).mpr hb)]
    ring
  · rw [disk_formula hp.le, shifted_diff, disk_right hp ha, disk_inside hp hc,
      disk_top hp hb, disk_right hp ha, primitive_low (hp.le.trans hb) hp.le hb]
    ring

lemma large_formula (hu : |u| ≤ 1/200) (hv : |v| ≤ 1/200)
    (hr : 105/100 ≤ r) (hr' : r ≤ 132/100) :
    angular (shifted u v) r = arcsin ((1+u)/r) + arcsin ((1+v)/r) - π/2 ∧
    disk (shifted u v) r = primitive (1+u) r + primitive (1+v) r -
      r ^ 2 * π / 4 - u - v - u * v := by
  have hp : 0 < r := by linarith
  have ha : 0 < 1 + u := by linarith [(abs_le.mp hu).1]
  have hb : 0 < 1 + v := by linarith [(abs_le.mp hv).1]
  have hc := origin_in hu hv (show 18/100 ≤ r by linarith)
  have hd := side_in hu hv hr
  have he : u ^ 2 + (1 + v) ^ 2 ≤ r ^ 2 := by rw [add_comm]; exact side_in hv hu hr
  have hf := far_out hu hv hr hr'
  constructor
  · rw [angular_formula _ hp, shifted_diff, cap_outside hp ha hb hf, cap_inside hp hc,
      cap_inside hp he, cap_inside hp hd]
    ring
  · rw [disk_formula hp.le, shifted_diff, disk_outside hp ha hb hf, disk_inside hp hc,
      disk_inside hp he, disk_inside hp hd]
    ring

def constantPart : Block :=
  ⟨fun _ => π/2, fun _ => -(π/2), fun r => r ^ 2 * π / 4, fun r => -(r ^ 2 * π / 4)⟩

def variablePart (u : ℝ) : Block :=
  ⟨fun r => -arcsin (u/r), fun r => arcsin ((1+u)/r),
   fun r => -primitive u r, fun r => primitive (1+u) r - u⟩

def mixedPart (u v : ℝ) : Block :=
  ⟨fun _ => 0, fun _ => 0, fun _ => u*v, fun _ => -(u*v)⟩

def coupling : ℝ := 1179580636 / 10000000000
def F (u : ℝ) := weighted (variablePart u)

lemma mixed_weight (u v : ℝ) : weighted (mixedPart u v) = -(coupling * u * v) := by
  simp only [weighted, mixedPart, coupling]
  ring

lemma shifted_score (hu : |u| ≤ 1/200) (hv : |v| ≤ 1/200) :
    priceB.score (shifted u v) =
      weighted constantPart + F u + F v - coupling * u * v := by
  rw [score_eq, sub_eq_add_neg, ← mixed_weight, F, F, ← weighted_plus, ← weighted_plus,
    ← weighted_plus]
  apply weighted_congr
  · intro r hr hr'
    simp only [dataAt, Block.plus, constantPart, variablePart, mixedPart,
      (small_formula hu hv hr hr').1]
    ring
  · intro r hr hr'
    simp only [dataAt, Block.plus, constantPart, variablePart, mixedPart,
      (large_formula hu hv hr hr').1]
    ring
  · intro r hr hr'
    simp only [dataAt, Block.plus, constantPart, variablePart, mixedPart,
      (small_formula hu hv hr hr').2]
    ring
  · intro r hr hr'
    simp only [dataAt, Block.plus, constantPart, variablePart, mixedPart,
      (large_formula hu hv hr hr').2]
    ring

end
end Twelve.Inner
end

/-! ## InnerDeriv -/
section
/- Differentiation in the position coordinate (the radius is kept fixed). -/
namespace Twelve.Inner
open Real
noncomputable section

lemma asin_deriv {r x : ℝ} (hr : 0 < r) (h : x ^ 2 < r ^ 2) :
    HasDerivAt (fun z => arcsin (z / r)) (1 / √(r ^ 2 - x ^ 2)) x := by
  have hl : -1 < x / r := by rw [lt_div_iff₀ hr]; nlinarith
  have hu : x / r < 1 := (div_lt_one hr).mpr (by nlinarith)
  have hrt : 0 < √(r ^ 2 - x ^ 2) := Real.sqrt_pos.2 (sub_pos.mpr h)
  have eq : √(1 - (x / r) ^ 2) = √(r ^ 2 - x ^ 2) / r := by
    rw [show 1 - (x / r) ^ 2 = (r ^ 2 - x ^ 2) / r ^ 2 by field_simp,
      Real.sqrt_div (sub_nonneg.mpr h.le), Real.sqrt_sq hr.le]
  have hd := (Real.hasDerivAt_arcsin hl.ne' hu.ne).comp x ((hasDerivAt_id' x).div_const r)
  simp only [Function.comp_def, eq] at hd
  convert (config := {preTransparency := .default, postTransparency := .default}) hd using 1
  field_simp

lemma root_deriv {r x : ℝ} (h : x ^ 2 < r ^ 2) :
    HasDerivAt (fun z => √(r ^ 2 - z ^ 2)) (-x / √(r ^ 2 - x ^ 2)) x := by
  have hd := (((hasDerivAt_id' x).pow 2).const_sub (r ^ 2)).sqrt (sub_pos.mpr h).ne'
  simp only [Pi.pow_apply] at hd
  convert (config := {preTransparency := .default, postTransparency := .default}) hd using 1
  ring

lemma primitive_deriv {r x : ℝ} (hr : 0 < r) (h : x ^ 2 < r ^ 2) :
    HasDerivAt (fun z => primitive z r) (√(r ^ 2 - x ^ 2)) x := by
  have hrt : 0 < √(r ^ 2 - x ^ 2) := Real.sqrt_pos.2 (sub_pos.mpr h)
  have hd := (((asin_deriv hr h).const_mul (r ^ 2)).add
    ((hasDerivAt_id' x).mul (root_deriv h))).div_const 2
  convert (config := {preTransparency := .default, postTransparency := .default}) hd using 1
  field_simp
  nlinarith [Real.sq_sqrt (sub_nonneg.mpr h.le)]

lemma asin_second {r x : ℝ} (h : x ^ 2 < r ^ 2) :
    HasDerivAt (fun z => 1 / √(r ^ 2 - z ^ 2)) (x / (√(r ^ 2 - x ^ 2)) ^ 3) x := by
  have hrt : 0 < √(r ^ 2 - x ^ 2) := Real.sqrt_pos.2 (sub_pos.mpr h)
  have hd := (hasDerivAt_const x (1 : ℝ)).div (root_deriv h) hrt.ne'
  convert (config := {preTransparency := .default, postTransparency := .default}) hd using 1
  field_simp
  ring

end
end Twelve.Inner
end

/-! ## InnerSlope -/
section
/- The balancing equation for wt57 is exactly stationarity of the separated summand. -/
namespace Twelve.Inner
open Real
noncomputable section
set_option maxHeartbeats 1400000

def slopePart (u : ℝ) : Block :=
  ⟨fun r => -(1 / √(r ^ 2 - u ^ 2)), fun r => 1 / √(r ^ 2 - (1+u) ^ 2),
   fun r => -√(r ^ 2 - u ^ 2), fun r => √(r ^ 2 - (1+u) ^ 2) - 1⟩

def curvaturePart (u : ℝ) : Block :=
  ⟨fun r => -(u / √(r ^ 2 - u ^ 2) ^ 3),
   fun r => (1+u) / √(r ^ 2 - (1+u) ^ 2) ^ 3,
   fun r => -(-u / √(r ^ 2 - u ^ 2)),
   fun r => -(1+u) / √(r ^ 2 - (1+u) ^ 2)⟩

def slopeF (u : ℝ) := weighted (slopePart u)
def curvatureF (u : ℝ) := weighted (curvaturePart u)

lemma shifted_deriv {t d : ℝ} {f : ℝ → ℝ} (h : HasDerivAt f d (1+t)) :
    HasDerivAt (fun x => f (1+x)) d t := by
  simpa only [Function.comp_def, mul_one] using h.comp t ((hasDerivAt_id' t).const_add 1)

lemma deriv_F {t : ℝ} (ht : |t| ≤ 1/200) : HasDerivAt F (slopeF t) t := by
  apply weighted_deriv (f := variablePart) (g := slopePart t)
  · intro r hr _
    exact (asin_deriv (by linarith) (small_square ht hr)).neg
  · intro r hr _
    exact shifted_deriv (asin_deriv (by linarith) (large_square ht hr))
  · intro r hr _
    exact (Inner.primitive_deriv (by linarith) (small_square ht hr)).neg
  · intro r hr _
    exact (shifted_deriv (Inner.primitive_deriv (by linarith) (large_square ht hr))).sub
      (hasDerivAt_id' t)

lemma deriv_slope {t : ℝ} (ht : |t| ≤ 1/200) : HasDerivAt slopeF (curvatureF t) t := by
  apply weighted_deriv (f := slopePart) (g := curvaturePart t)
  · intro r hr _
    exact (asin_second (small_square ht hr)).neg
  · intro r hr _
    exact shifted_deriv (asin_second (large_square ht hr))
  · intro r hr _
    exact (root_deriv (small_square ht hr)).neg
  · intro r hr _
    exact (shifted_deriv (root_deriv (large_square ht hr))).sub_const 1

lemma slope_zero : slopeF 0 = 0 := by
  simp only [slopeF, weighted, slopePart, add_zero, zero_pow (by decide : 2 ≠ 0),
    sub_zero, one_pow, wt57,
    sqrt_sq (show (0:ℝ) ≤ 57/100 by norm_num), sqrt_sq (show (0:ℝ) ≤ 58/100 by norm_num),
    sqrt_sq (show (0:ℝ) ≤ 70/100 by norm_num), sqrt_sq (show (0:ℝ) ≤ 18/100 by norm_num),
    sqrt_sq (show (0:ℝ) ≤ 95/100 by norm_num), sqrt_sq (show (0:ℝ) ≤ 97/100 by norm_num),
    sqrt_sq (show (0:ℝ) ≤ 98/100 by norm_num), sqrt_sq (show (0:ℝ) ≤ 99/100 by norm_num)]
  ring

end
end Twelve.Inner
end

/-! ## InnerMinimum -/
section
/- A twofold application of the mean value theorem gives a sharp equality case. -/
namespace Twelve.Inner
open Real Set
noncomputable section

lemma mvt_from_zero (f d : ℝ → ℝ) {x : ℝ} (hx : |x| ≤ 1/200) (hne : x ≠ 0)
    (hd : ∀ t : ℝ, |t| ≤ 1/200 → HasDerivAt f (d t) t) :
    ∃ c : ℝ, |c| ≤ 1/200 ∧ 0 < c*x ∧ f x - f 0 = d c * x := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  rcases lt_or_gt_of_ne hne with hx'|hx'
  · have ins (t : ℝ) (ht : t ∈ Icc x 0) : |t| ≤ 1/200 :=
      abs_le.mpr ⟨hl.trans ht.1, ht.2.trans (by norm_num)⟩
    obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f d hx'
      (fun t ht => (hd t (ins t ht)).continuousAt.continuousWithinAt)
      (fun t ht => hd t (ins t (Ioo_subset_Icc_self ht)))
    refine ⟨c, ins c (Ioo_subset_Icc_self hc), mul_pos_of_neg_of_neg hc.2 hx', ?_⟩
    have he' := (eq_div_iff (sub_pos.mpr hx').ne').mp he
    linarith
  · have ins (t : ℝ) (ht : t ∈ Icc 0 x) : |t| ≤ 1/200 :=
      abs_le.mpr ⟨le_trans (by norm_num) ht.1, ht.2.trans hu⟩
    obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f d hx'
      (fun t ht => (hd t (ins t ht)).continuousAt.continuousWithinAt)
      (fun t ht => hd t (ins t (Ioo_subset_Icc_self ht)))
    refine ⟨c, ins c (Ioo_subset_Icc_self hc), mul_pos hc.1 hx', ?_⟩
    have he' := (eq_div_iff (sub_pos.mpr hx').ne').mp he
    linarith

def adjusted (t : ℝ) := F t - coupling/2 * t^2
def adjustedSlope (t : ℝ) := slopeF t - coupling * t

lemma adjusted_deriv (t : ℝ) (ht : |t| ≤ 1/200) :
    HasDerivAt adjusted (adjustedSlope t) t := by
  have h := (deriv_F ht).sub (((hasDerivAt_id' t).pow 2).const_mul (coupling/2))
  unfold adjustedSlope
  convert (config := {preTransparency := .default, postTransparency := .default}) h using 1
  ring

lemma adjusted_second (t : ℝ) (ht : |t| ≤ 1/200) :
    HasDerivAt adjustedSlope (curvatureF t - coupling) t := by
  simpa only [mul_one] using! (deriv_slope ht).sub ((hasDerivAt_id' t).const_mul coupling)

lemma adjusted_min (hcurv : ∀ t : ℝ, |t| ≤ 1/200 → coupling < curvatureF t)
    {u : ℝ} (hu : |u| ≤ 1/200) :
    adjusted 0 ≤ adjusted u ∧ (adjusted u = adjusted 0 → u = 0) := by
  by_cases h : u = 0
  · simp [h]
  obtain ⟨c,hc,hp,he⟩ := mvt_from_zero adjusted adjustedSlope hu h adjusted_deriv
  have hc' : c ≠ 0 := left_ne_zero_of_mul hp.ne'
  obtain ⟨b,hb,_,hg⟩ := mvt_from_zero adjustedSlope (fun t => curvatureF t - coupling)
    hc hc' adjusted_second
  have hz : adjustedSlope 0 = 0 := by simp [adjustedSlope, slope_zero]
  rw [hz, sub_zero] at hg
  have hs : adjusted 0 < adjusted u := by
    rw [← sub_pos, he, hg, mul_assoc]
    exact mul_pos (sub_pos.mpr (hcurv b hb)) hp
  exact ⟨hs.le, fun eq => (hs.ne' eq).elim⟩

theorem central_of_curvature (hcurv : ∀ t : ℝ, |t| ≤ 1/200 → coupling < curvatureF t)
    (x y : ℝ) (hx : |x-1/2| ≤ 1/200) (hy : |y-1/2| ≤ 1/200) :
    priceB.score P ≤ priceB.score (xy x y) ∧
    (priceB.score (xy x y) = priceB.score P → xy x y = P) := by
  let u := x - 1/2
  let v := y - 1/2
  have hxy : xy x y = shifted u v := by
    unfold shifted u v
    rw [add_sub_cancel, add_sub_cancel]
  have h0 : |(0:ℝ)| ≤ 1/200 := by norm_num
  have hp : P = shifted 0 0 := by simp [P, shifted, xy]
  rw [hxy, hp, shifted_score hx hy, shifted_score h0 h0]
  obtain ⟨hu,eu⟩ := adjusted_min hcurv hx
  obtain ⟨hv,ev⟩ := adjusted_min hcurv hy
  have hb := mul_nonneg (show 0 ≤ coupling/2 by unfold coupling; norm_num) (sq_nonneg (u-v))
  unfold u v at hb
  unfold adjusted at hu hv
  constructor
  · linarith only [hu, hv, hb]
  · intro he
    have eu' : u = 0 := eu (by unfold adjusted; linarith only [he, hu, hv, hb])
    have ev' : v = 0 := ev (by unfold adjusted; linarith only [he, hu, hv, hb])
    rw [eu', ev']

end
end Twelve.Inner
end

/-! ## Bisection -/
section
/- A directed, pure integer angle algorithm using the logistic map.
    The angle unit here is a quarter of a turn. -/
namespace Twelve.Ang
open Real
noncomputable section

def phi (x : ℝ) := arcsin √x
lemma mono : Monotone phi :=
  fun _ _ h => arcsin_le_arcsin (sqrt_le_sqrt h)
lemma range_phi (x : ℝ) : 0 ≤ phi x ∧ phi x ≤ π/2 :=
  ⟨arcsin_nonneg.mpr (sqrt_nonneg _),arcsin_le_pi_div_two _⟩
lemma half : phi (1/2) = π/4 := by
  have h : √((1:ℝ)/2) = sin (π/4) := by
    rw [sin_pi_div_four]
    have h1 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 1/2 by norm_num)
    nlinarith [sqrt_nonneg (2:ℝ), sqrt_nonneg ((1:ℝ)/2)]
  rw [phi,h,arcsin_sin] <;> linarith [pi_pos]

lemma double {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    phi (4*x*(1-x)) = if x ≤ 1/2 then 2*phi x else π-2*phi x := by
  have hs : sin (phi x) = √x :=
    sin_arcsin (by linarith [sqrt_nonneg x]) (sqrt_le_one.mpr hu)
  have hh : sin (phi x)^2 = x := by rw [hs,sq_sqrt hx]
  have h : √(4*x*(1-x)) = sin (2*phi x) := by
    have hc : cos (phi x)^2 = 1-x := by linarith [sin_sq_add_cos_sq (phi x)]
    have he : sin (2*phi x)^2 = 4*x*(1-x) := by
      rw [sin_two_mul,mul_pow,mul_pow,hh,hc]
      ring
    rw [← he,sqrt_sq (sin_nonneg_of_nonneg_of_le_pi
      (by linarith [(range_phi x).1]) (by linarith [(range_phi x).2]))]
  change arcsin √(4*x*(1-x)) = _
  rw [h]
  split
  · next hh' =>
    have he := mono hh'
    rw [half] at he
    apply arcsin_sin <;> linarith [pi_pos,(range_phi x).1]
  · next hh' =>
    have he := mono (le_of_not_ge hh')
    rw [half] at he
    rw [← sin_pi_sub (2*phi x)]
    apply arcsin_sin <;> linarith [pi_pos,(range_phi x).2]

def Dir (up : Bool) (v actual : ℝ) := if up then actual ≤ v else v ≤ actual
end

/- One-sided integer quotient, clipped at the scale. -/

lemma go_le (m k i : ℕ) (up : Bool) : go m k i up ≤ 2^k := by
  induction k generalizing i up with
  | zero => cases up <;> simp [go]
  | succ k ih =>
    rw [go]
    split
    · exact (ih _ _).trans (by rw [pow_succ]; omega)
    · exact Nat.sub_le _ _

lemma qr_le (m n d : ℕ) (up : Bool) : qr m n d up ≤ m := min_le_left _ _
lemma qr_sound {m n d : ℕ} (hm : 0 < m) (hd : 0 < d)
    (hn : (n:ℝ) ≤ (m:ℝ)*d) (up : Bool) :
    Dir up ((qr m n d up:ℝ)/m) ((n:ℝ)/d/m) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  cases up
  · simp only [Dir,qr,Bool.false_eq_true,ite_false,Nat.add_zero]
    apply div_le_div_of_nonneg_right _ hm'.le
    rw [le_div_iff₀ hd']
    exact_mod_cast (Nat.mul_le_mul_right d (min_le_right m (n/d))).trans
      (Nat.div_mul_le_self n d)
  · simp only [Dir,qr,ite_true,Nat.cast_min,Nat.cast_add,Nat.cast_one]
    apply div_le_div_of_nonneg_right _ hm'.le
    apply le_min ((div_le_iff₀ hd').mpr hn)
    rw [div_le_iff₀ hd',mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ n hd).le

lemma qr_phi {m n d : ℕ} {z : ℝ} (hm : 0 < m) (hd : 0 < d)
    (eq : (n:ℝ)/d/m = z) (hz : z ≤ 1) (up : Bool) :
    Dir up (phi ((qr m n d up:ℝ)/m)) (phi z) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hb := eq.le.trans hz
  rw [div_le_iff₀ hm',one_mul,div_le_iff₀ hd'] at hb
  have he := qr_sound hm hd hb up
  rw [eq] at he
  cases up <;> exact mono he

end Twelve.Ang
end

/-! ## Directed -/
section
namespace Twelve.Ang
open Real

lemma dir_trans {up : Bool} {x y z : ℝ} (h : Dir up x y) (g : Dir up y z) :
    Dir up x z := by cases up <;> exact le_trans (by first | exact h | exact g) (by first | exact g | exact h)

lemma dir_mul {up : Bool} {x y c : ℝ} (hc : 0 ≤ c) (h : Dir up x y) :
    Dir up (c*x) (c*y) := by cases up <;> exact mul_le_mul_of_nonneg_left h hc

lemma go_correct {m : ℕ} (hm : 0 < m) (k i : ℕ) (hi : i ≤ m) (up : Bool) :
    Dir up ((go m k i up : ℝ) * (π/2)) ((2:ℝ)^k * phi ((i:ℝ)/m)) := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  induction k generalizing i up with
  | zero =>
    cases up <;> simp only [Dir,go, Bool.false_eq_true, ite_false,ite_true,Nat.cast_one,
      Nat.cast_zero,one_mul,zero_mul,pow_zero]
    · exact (range_phi _).1
    · exact (range_phi _).2
  | succ k ih =>
    let x := (i:ℝ)/m
    have hx : 0 ≤ x := by unfold x; positivity
    have hx1 : x ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast hi)
    have e : (((4*i*(m-i) : ℕ):ℝ)/m/m) = 4*x*(1-x) := by
      unfold x
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hi]
      push_cast
      field_simp
    have hstep (b : Bool) :
        Dir b ((go m k (qr m (4*i*(m-i)) m b) b : ℝ) * (π/2))
          ((2:ℝ)^k * phi (4*x*(1-x))) :=
      dir_trans (ih _ (qr_le _ _ _ _) b)
        (dir_mul (by positivity) (qr_phi hm hm e (by nlinarith [sq_nonneg (2*x-1)]) b))
    have cut : x ≤ 1/2 ↔ 2*i ≤ m := by
      unfold x
      rw [div_le_iff₀ hp]
      constructor
      · intro h
        have h' : 2*(i:ℝ) ≤ m := by linarith
        exact_mod_cast h'
      · intro h
        have h' : 2*(i:ℝ) ≤ m := by exact_mod_cast h
        linarith
    rw [go]
    split
    · next h =>
      have a := hstep up
      rw [double hx hx1, ite_eq_left (cut.mpr h),← mul_assoc,← pow_succ] at a
      exact a
    · next h =>
      have a := hstep (!up)
      rw [double hx hx1,ite_eq_right (mt cut.mp h)] at a
      have hv := go_le m k (qr m (4*i*(m-i)) m (!up)) (!up)
      rw [Nat.cast_sub (hv.trans (show 2^k ≤ 2^(k+1) by rw [pow_succ]; omega))]
      push_cast
      change Dir up _ ((2:ℝ)^(k+1)*phi x)
      cases up <;> simp only [Dir,Bool.not_false,Bool.not_true,Bool.false_eq_true,
        ite_false,ite_true,pow_succ] at a ⊢ <;> linarith only [a]

theorem fastGo_eq (m k i : Nat) (up : Bool) : fastGo m k i up = go m k i up := by
  induction k generalizing i up with
  | zero => cases up <;> rfl
  | succ n ih =>
    have flip : 1 - (bif up then 1 else 0 : Nat) = (bif !up then 1 else 0) := by
      cases up <;> rfl
    have clip (b : Bool) :
        m - (m - (4*i*(m-i)/m + (bif b then 1 else 0))) = qr m (4*i*(m-i)) m b := by
      rw [Nat.sub_sub_eq_min]
      cases b <;> rfl
    rw [go]
    change (bif Nat.ble (2*i) m then
      fastState m n (m - (m - (4*i*(m-i)/m + (bif up then 1 else 0)))) (bif up then 1 else 0)
      else 2^(n+1) -
        fastState m n (m - (m - (4*i*(m-i)/m + (1 - (bif up then 1 else 0)))))
          (1 - (bif up then 1 else 0))) = _
    rw [flip, clip, clip]
    by_cases h : 2*i ≤ m
    · have he : Nat.ble (2*i) m = true := by rwa [Nat.ble_eq]
      rw [ite_eq_left h, he]
      exact ih _ up
    · have he : Nat.ble (2*i) m = false := by
        apply Bool.eq_false_iff.mpr
        exact fun hb => h (Nat.ble_eq.mp hb)
      rw [ite_eq_right h, he]
      exact congrArg (fun t => 2^(n+1) - t) (ih _ (!up))

theorem estimate_correct {m r : ℕ} (hm : 0 < m) (hr : 0 < r) (k a : ℕ) (up : Bool) :
    Dir up ((estimate m k a r up : ℝ)*(π/2)) ((2:ℝ)^k * arcsin ((a:ℝ)/r)) := by
  have hp : (0:ℝ) < r := by exact_mod_cast hr
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  simp only [estimate, fastGo_eq]
  split
  · next h =>
    rw [arcsin_of_one_le ((one_le_div hp).mpr (by exact_mod_cast h))]
    push_cast
    cases up <;> exact le_rfl
  · next h =>
    have ht : (a:ℝ)/r ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast (le_of_not_ge h))
    have h0 : 0 ≤ (a:ℝ)/r := by positivity
    have eq : ((a*a*m:ℕ):ℝ)/(↑(r*r:ℕ):ℝ)/m = ((a:ℝ)/r)^2 := by
      push_cast
      field_simp
    have hq := qr_phi hm (Nat.mul_pos hr hr) eq (by nlinarith) up
    unfold phi at hq
    rw [sqrt_sq h0] at hq
    exact dir_trans (go_correct hm k _ (qr_le _ _ _ _) up) (dir_mul (by positivity) hq)
end Twelve.Ang
end

/-! ## Span -/
section
namespace Twelve.Ang
open Real
noncomputable section

def pt (x : ℕ) : ℝ := (x:ℝ) / scale

lemma pt_mono : Monotone pt := fun _ _ h =>
  div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

lemma pt_dist (x y : ℕ) (h : y ≤ x) : pt (x-y) = pt x - pt y := by
  rw [pt,pt,pt,Nat.cast_sub h,sub_div]
lemma pt_plus (x y : ℕ) : pt (x+y) = pt x + pt y := by
  rw [pt,pt,pt,Nat.cast_add,add_div]
lemma pt_mid : pt mid = 1/2 := by norm_num [pt,mid,scale]
lemma pt_pos {x : ℕ} (h : 0 < x) : 0 < pt x := by
  unfold pt scale
  positivity
lemma pt_nonneg (x : ℕ) : 0 ≤ pt x := by unfold pt; positivity
lemma pt_zero : pt 0 = 0 := by simp [pt]

lemma pt_ratio (x r : ℕ) : pt x / pt r = (x:ℝ) / r := by
  have h : (scale:ℝ) ≠ 0 := by norm_num [scale]
  unfold pt
  rw [div_div_div_cancel_right₀ h]

def uval (k : ℕ) (x : ℝ) := (2:ℝ)^k * x / (π/2)

lemma uval_mono (k : ℕ) : Monotone (uval k) :=
  fun _ _ h => div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity))
    pi_div_two_pos.le
lemma uval_half (k : ℕ) : uval k (π/2) = (2^k:ℕ) := by
  unfold uval
  push_cast
  field_simp
lemma uval_add (k : ℕ) (x y : ℝ) : uval k (x+y) = uval k x + uval k y := by
  unfold uval;ring
lemma uval_sub (k : ℕ) (x y : ℝ) : uval k (x-y) = uval k x - uval k y := by
  unfold uval;ring
lemma uval_zero (k : ℕ) : uval k 0 = 0 := by simp [uval]
lemma uval_min (k : ℕ) (x y : ℝ) : uval k (min x y) = min (uval k x) (uval k y) :=
  (uval_mono k).map_min
lemma uval_max (k : ℕ) (x y : ℝ) : uval k (max x y) = max (uval k x) (uval k y) :=
  (uval_mono k).map_max

lemma wid_lo {r : ℕ} (hr : 0 < r) (k n : ℕ) {x : ℝ} (h : pt n ≤ x ∨ n=0) :
    (estimate base k n r false : ℝ) ≤ uval k (width (pt r) x) := by
  have b := estimate_correct (by norm_num [base] : 0 < base) hr k n false
  apply (le_div_iff₀ pi_div_two_pos).mpr
  apply le_trans (show _ ≤ _ from b)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← pt_ratio]
  rcases h with h|h
  · exact (arcsin_le_arcsin (div_le_div_of_nonneg_right h (pt_nonneg _))).trans (le_max_left _ _)
  · rw [h,pt_zero,zero_div,arcsin_zero]
    exact (width_mem _ _).1

lemma wid_hi {r : ℕ} (hr : 0 < r) (k n : ℕ) {x : ℝ} (h : x ≤ pt n) :
    uval k (width (pt r) x) ≤ (estimate base k n r true : ℝ) := by
  have b := estimate_correct (by norm_num [base] : 0 < base) hr k n true
  apply (div_le_iff₀ pi_div_two_pos).mpr
  apply le_trans _ (show _ ≤ _ from b)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← pt_ratio,← width_pos_arg (pt_pos hr) (pt_nonneg _)]
  exact width_mono (pt_pos hr) h

end
end Twelve.Ang
end

/-! ## Interval -/
section
namespace Twelve

namespace IV

lemma Dpos : (0:ℤ) < D := by decide
lemma Dreal : (0:ℝ) < D := by exact_mod_cast Dpos
noncomputable def rd (n : ℤ) := (n:ℝ) / D
def Has (A : IV) (v : ℝ) : Prop := rd A.lo ≤ v ∧ v ≤ rd A.hi

variable {A B : IV} {x y : ℝ}
lemma rd_mono : Monotone rd := fun _ _ h =>
  div_le_div_of_nonneg_right (by exact_mod_cast h) Dreal.le
lemma rd_lt {m n : ℤ} (h : m < n) : rd m < rd n :=
  div_lt_div_of_pos_right (by exact_mod_cast h) Dreal
@[simp] lemma rd_zero : rd 0 = 0 := by simp [rd]
lemma rd_add (m n : ℤ) : rd (m+n) = rd m + rd n := by
  simp [rd,add_div]
lemma rd_neg (m : ℤ) : rd (-m) = -rd m := by simp [rd,neg_div]
lemma lit_ok (n : ℤ) : (lit n).Has (rd n) := ⟨le_rfl,le_rfl⟩
lemma num_ok (n : ℤ) : (num n).Has (n:ℝ) := by
  have h : rd (n*D) = (n:ℝ) := by
    rw [rd,Int.cast_mul,mul_div_cancel_right₀ _ Dreal.ne']
  exact ⟨h.le,h.ge⟩
lemma zero : (num 0).Has 0 := by simpa using num_ok 0
lemma one : (num 1).Has 1 := by simpa using num_ok 1

lemma Has.neg (h : A.Has x) : A.neg.Has (-x) := by
  unfold Has IV.neg
  simp only [rd_neg,neg_le_neg_iff]
  exact ⟨h.2,h.1⟩

lemma Has.add (h : A.Has x) (g : B.Has y) : (A.plus B).Has (x+y) := by
  simp only [Has,plus,rd_add]
  exact ⟨add_le_add h.1 g.1,add_le_add h.2 g.2⟩

lemma Has.sub (h : A.Has x) (g : B.Has y) : (A.sub B).Has (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

lemma Has.left (B : IV) (h : A.Has x) : (A.join B).Has x :=
  ⟨(rd_mono (min_le_left _ _)).trans h.1, h.2.trans (rd_mono (le_max_left _ _))⟩
lemma Has.right (A : IV) (h : B.Has x) : (A.join B).Has x :=
  ⟨(rd_mono (min_le_right _ _)).trans h.1, h.2.trans (rd_mono (le_max_right _ _))⟩
lemma Has.lt (h : A.Has x) (g : B.Has y) (hs : A.hi < B.lo) : x < y :=
  h.2.trans_lt ((rd_lt hs).trans_le g.1)
lemma Has.pos (h : A.Has x) (hs : 0 < A.lo) : 0 < x :=
  (by simpa using rd_lt hs : (0:ℝ) < rd A.lo).trans_le h.1

lemma pdown {k m n : ℤ} (h : k ≤ m*n) : rd (k/D) ≤ rd m * rd n := by
  have hv : ((k/D:ℤ):ℝ)*D ≤ (m:ℝ)*n := by
    exact_mod_cast (Int.ediv_mul_le k Dpos.ne').trans h
  unfold rd
  have hd := Dreal
  field_simp
  exact hv

lemma pup {k m n : ℤ} (h : m*n ≤ k) : rd m * rd n ≤ rd (k/D+1) := by
  have hv : (m:ℝ)*n ≤ (((k/D:ℤ):ℝ)+1)*D := by
    exact_mod_cast h.trans (Int.lt_ediv_add_one_mul_self k Dpos).le
  unfold rd
  push_cast
  have hd := Dreal
  field_simp
  simpa only [mul_comm] using hv

theorem lowI_eq (a b : Int) : lowI a b = min a b := by
  cases a <;> cases b <;> simp only [lowI, Int.min_def,
    show ∀ n : Nat, Int.ofNat n = (n:Int) from fun _ => rfl,
    show ∀ a b : Nat, Nat.sub a b = a - b from fun _ _ => rfl,
    show ∀ a b : Nat, Nat.add a b = a + b from fun _ _ => rfl] <;> split <;> omega

theorem highI_eq (a b : Int) : highI a b = max a b := by
  cases a <;> cases b <;> simp only [highI, Int.max_def,
    show ∀ n : Nat, Int.ofNat n = (n:Int) from fun _ => rfl,
    show ∀ a b : Nat, Nat.sub a b = a - b from fun _ _ => rfl,
    show ∀ a b : Nat, Nat.add a b = a + b from fun _ _ => rfl] <;> split <;> omega

theorem fastMul_eq (A B : IV) : fastMul A B = mulRef A B := by
  simp only [fastMul, mulRef, lowI_eq, highI_eq]
  rfl

lemma Has.mul (h : A.Has x) (g : B.Has y) : (A.mul B).Has (x*y) := by
  rw [IV.mul, fastMul_eq]
  unfold Has IV.mulRef
  dsimp only
  constructor
  · rcases le_total 0 x with hx|hx
    · apply le_trans _ (mul_le_mul_of_nonneg_left g.1 hx)
      rcases le_total 0 (rd B.lo) with hb|hb
      · exact (pdown ((min_le_left _ _).trans (min_le_left _ _))).trans (mul_le_mul_of_nonneg_right h.1 hb)
      · exact (pdown ((min_le_right _ _).trans (min_le_left _ _))).trans (mul_le_mul_of_nonpos_right h.2 hb)
    · apply le_trans _ (mul_le_mul_of_nonpos_left g.2 hx)
      rcases le_total 0 (rd B.hi) with hb|hb
      · exact (pdown ((min_le_left _ _).trans (min_le_right _ _))).trans (mul_le_mul_of_nonneg_right h.1 hb)
      · exact (pdown ((min_le_right _ _).trans (min_le_right _ _))).trans (mul_le_mul_of_nonpos_right h.2 hb)
  · rcases le_total 0 x with hx|hx
    · apply le_trans (mul_le_mul_of_nonneg_left g.2 hx)
      rcases le_total 0 (rd B.hi) with hb|hb
      · exact (mul_le_mul_of_nonneg_right h.2 hb).trans (pup ((le_max_right _ _).trans (le_max_right _ _)))
      · exact (mul_le_mul_of_nonpos_right h.1 hb).trans (pup ((le_max_right _ _).trans (le_max_left _ _)))
    · apply le_trans (mul_le_mul_of_nonpos_left g.1 hx)
      rcases le_total 0 (rd B.lo) with hb|hb
      · exact (mul_le_mul_of_nonneg_right h.2 hb).trans (pup ((le_max_left _ _).trans (le_max_right _ _)))
      · exact (mul_le_mul_of_nonpos_right h.1 hb).trans (pup ((le_max_left _ _).trans (le_max_left _ _)))

lemma Has.sq (h : A.Has x) : A.sq.Has (x^2) := by rw [pow_two]; exact h.mul h
end IV
end Twelve
end

/-! ## RootsIV -/
section
namespace Twelve.IV
open Real
variable {A B : IV} {x y : ℝ}

lemma inv_lo {a : ℤ} (ha : 0 < a) : rd (D*D/a) ≤ (rd a)⁻¹ := by
  have h : ((D*D/a:ℤ):ℝ)*a ≤ (D:ℝ)*D := by
    exact_mod_cast Int.ediv_mul_le (D*D) ha.ne'
  have hD := Dreal
  have hA : (0:ℝ) < a := by exact_mod_cast ha
  unfold rd
  field_simp
  nlinarith only [h]
lemma inv_hi {a : ℤ} (ha : 0 < a) : (rd a)⁻¹ ≤ rd (D*D/a+1) := by
  have h : (D:ℝ)*D ≤ (((D*D/a:ℤ):ℝ)+1)*a := by
    exact_mod_cast (Int.lt_ediv_add_one_mul_self (D*D) ha).le
  have hD := Dreal
  have hA : (0:ℝ) < a := by exact_mod_cast ha
  unfold rd
  push_cast
  field_simp
  nlinarith only [h]

lemma Has.inv (h : A.Has x) (ha : 0 < A.lo) : A.inv.Has x⁻¹ := by
  have hp : 0 < A.hi := by
    by_contra! hh
    have hv := h.2.trans (rd_mono hh)
    rw [rd_zero] at hv
    exact (h.pos ha).not_ge hv
  have hl : 0 < rd A.lo := by simpa using rd_lt ha
  have a := one_div_le_one_div_of_le (h.pos ha) h.2
  have b := one_div_le_one_div_of_le hl h.1
  simp only [one_div] at a b
  exact ⟨(inv_lo hp).trans a,b.trans (inv_hi ha)⟩

lemma Has.div (h : A.Has x) (g : B.Has y) (hb : 0 < B.lo) : (A.quot B).Has (x/y) := by
  rw [div_eq_mul_inv]
  exact h.mul (g.inv hb)

lemma sqrt_bracket (a : ℤ) : rd (rtN a) ≤ √(rd a) ∧ √(rd a) ≤ rd (rtN a + 1) := by
  have hD := Dreal
  have hN : 0 ≤ rtN a := Int.natCast_nonneg _
  have h0 : 0 ≤ rd (rtN a+1) := by
    rw [← rd_zero]
    apply rd_mono
    omega
  rcases le_or_gt a 0 with ha|ha
  · have hh : (a*D).toNat = 0 := Int.toNat_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg ha Dpos.le)
    have hr : rtN a = 0 := by simp [rtN,hh]
    rw [sqrt_eq_zero_of_nonpos ((rd_mono ha).trans_eq rd_zero)]
    exact ⟨by rw [hr,rd_zero],h0⟩
  have hh : ((a*D).toNat:ℤ) = a*D := Int.toNat_of_nonneg (mul_pos ha Dpos).le
  have hl : (rtN a)^2 ≤ a*D := by
    conv_rhs => rw [← hh]
    unfold rtN
    exact_mod_cast (Nat.le_sqrt'.mp le_rfl : (a*D).toNat.sqrt ^ 2 ≤ (a*D).toNat)
  have hu : a*D ≤ (rtN a+1)^2 := by
    conv_lhs => rw [← hh]
    unfold rtN
    exact_mod_cast (Nat.sqrt_lt'.mp (Nat.lt_succ_self (a*D).toNat.sqrt)).le
  constructor
  · apply Real.le_sqrt_of_sq_le
    have e : (rtN a:ℝ)^2 ≤ (a:ℝ)*D := by exact_mod_cast hl
    unfold rd
    field_simp
    nlinarith only [e]
  · apply Real.sqrt_le_iff.mpr
    refine ⟨h0,?_⟩
    have e : (a:ℝ)*D ≤ ((rtN a:ℝ)+1)^2 := by exact_mod_cast hu
    unfold rd
    push_cast
    field_simp
    nlinarith only [e]

lemma Has.sqrt (h : A.Has x) : A.root.Has √x :=
  ⟨(sqrt_bracket A.lo).1.trans (sqrt_le_sqrt h.1),
   (sqrt_le_sqrt h.2).trans (sqrt_bracket A.hi).2⟩

end Twelve.IV
end

/-! ## OuterBoxes -/
section
/- Elementary interval operations for derivative bounds. A Boolean flag
records whether every divisor used in the calculation had positive lower
endpoint. We require that flag in every numerical certificate below. -/

namespace Twelve.Outer
open Real

structure Box where
  iv : IV
  ok : Bool

namespace Box
def Has (A : Box) (x : ℝ) : Prop := A.ok = true → A.iv.Has x

instance : Add Box := ⟨fun A B => ⟨A.iv.plus B.iv, A.ok && B.ok⟩⟩
instance : Sub Box := ⟨fun A B => ⟨A.iv.sub B.iv, A.ok && B.ok⟩⟩
instance : Mul Box := ⟨fun A B => ⟨A.iv.mul B.iv, A.ok && B.ok⟩⟩
instance : Div Box :=
  ⟨fun A B => ⟨A.iv.quot B.iv, (A.ok && B.ok) && decide (0 < B.iv.lo)⟩⟩

def sq (A : Box) : Box := ⟨A.iv.sq, A.ok⟩
def root (A : Box) : Box := ⟨A.iv.root, A.ok⟩
def num (n : ℤ) : Box := ⟨IV.num n, true⟩
def rad (n : ℤ) : Box := ⟨IV.lit (n * 100000000000000), true⟩
def coeff (n : ℤ) : Box := ⟨IV.lit (n * 1000000), true⟩
def w127 : Box := ⟨⟨2742821951921687,2742821951921688⟩, true⟩

variable {A B : Box} {x y : ℝ}

lemma Has.add (h : A.Has x) (g : B.Has y) : (A+B).Has (x+y) := by
  intro H
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp (show (A.ok && B.ok) = true from H)
  exact (h ha).add (g hb)
lemma Has.sub (h : A.Has x) (g : B.Has y) : (A-B).Has (x-y) := by
  intro H
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp (show (A.ok && B.ok) = true from H)
  exact (h ha).sub (g hb)
lemma Has.mul (h : A.Has x) (g : B.Has y) : (A*B).Has (x*y) := by
  intro H
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp (show (A.ok && B.ok) = true from H)
  exact (h ha).mul (g hb)
lemma Has.div (h : A.Has x) (g : B.Has y) : (A/B).Has (x/y) := by
  intro H
  obtain ⟨hab,hp⟩ := Bool.and_eq_true_iff.mp
    (show ((A.ok && B.ok) && decide (0 < B.iv.lo)) = true from H)
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hab
  exact (h ha).div (g hb) (of_decide_eq_true hp)
lemma Has.sq (h : A.Has x) : A.sq.Has (x^2) := fun H => (h H).sq
lemma Has.root (h : A.Has x) : A.root.Has √x := fun H => (h H).sqrt

lemma one : (num 1).Has 1 := fun _ => IV.one
lemma two : (num 2).Has 2 := by
  intro _
  change (IV.num 2).Has 2
  simpa using IV.num_ok 2
lemma five : (num 5).Has 5 := by
  intro _
  change (IV.num 5).Has 5
  simpa using IV.num_ok 5

lemma rad_ok (n : ℤ) : (rad n).Has ((n : ℝ)/100) := by
  intro _
  apply (show IV.rd (n * 100000000000000) = (n : ℝ)/100 from by
    norm_num [IV.rd, IV.D, Ang.scale]; ring) ▸ IV.lit_ok _
lemma coeff_ok (n : ℤ) : (coeff n).Has ((n : ℝ)/10000000000) := by
  intro _
  apply (show IV.rd (n * 1000000) = (n : ℝ)/10000000000 from by
    norm_num [IV.rd, IV.D, Ang.scale]; ring) ▸ IV.lit_ok _
lemma w127_ok : w127.Has wt127 := by
  intro _
  norm_num [w127, IV.Has, IV.rd, IV.D, Ang.scale]
  constructor <;> linarith [wt127_box.1, wt127_box.2]

end Box
end Twelve.Outer
end

/-! ## OuterRoot -/
section
/- A short fixed-point Newton iteration proposes square root bounds.
Only their checked inequalities enter the soundness proof. -/

namespace Twelve.Outer.Box
open Real IV

def newton (n : ℤ) : ℕ → ℤ
  | 0 => 2 * D
  | k+1 => let z := newton n k; (z + n * D / z) / 2

def nr (A : Box) : Box :=
  let l := newton A.iv.lo 10 - 1
  let u := newton A.iv.hi 10 + 1
  ⟨⟨l,u⟩, A.ok && decide (l^2 ≤ A.iv.lo * D ∧ 0 ≤ u ∧ A.iv.hi * D ≤ u^2)⟩

private lemma sqrt_check {I : IV} {x : ℝ} {l u : ℤ}
    (h : I.Has x) (hc : l^2 ≤ I.lo * D ∧ 0 ≤ u ∧ I.hi * D ≤ u^2) :
    (IV.mk l u).Has √x := by
  have hD := Dreal
  constructor
  · refine le_trans ?_ (sqrt_le_sqrt h.1)
    apply Real.le_sqrt_of_sq_le
    have e : (l:ℝ)^2 ≤ (I.lo:ℝ)*D := by exact_mod_cast hc.1
    change rd l ^ 2 ≤ rd I.lo
    unfold rd
    field_simp
    nlinarith only [e]
  · refine le_trans (sqrt_le_sqrt h.2) ?_
    apply Real.sqrt_le_iff.mpr
    change 0 ≤ rd u ∧ rd I.hi ≤ rd u ^ 2
    refine ⟨(le_of_eq rd_zero.symm).trans (rd_mono hc.2.1),?_⟩
    have e : (I.hi:ℝ)*D ≤ (u:ℝ)^2 := by exact_mod_cast hc.2.2
    unfold rd
    field_simp
    nlinarith only [e]

lemma Has.nr {A : Box} {x : ℝ} (h : A.Has x) : A.nr.Has √x := by
  intro H
  let l := newton A.iv.lo 10 - 1
  let u := newton A.iv.hi 10 + 1
  obtain ⟨ha,hc⟩ := Bool.and_eq_true_iff.mp
    (show (A.ok && decide (l^2 ≤ A.iv.lo * D ∧ 0 ≤ u ∧ A.iv.hi * D ≤ u^2)) = true from H)
  exact sqrt_check (h ha) (of_decide_eq_true hc)

end Twelve.Outer.Box
end

/-! ## InnerInterval -/
section
/- Three closed intervals certify the diagonal curvature. The directed
rounding, square root inequalities and positivity of all denominators are
checked inside Lean. -/
namespace Twelve.Inner
open Real Outer Outer.Box

def w57 : Box := ⟨⟨1371954033216349, 1371954033216350⟩, true⟩

lemma w57_ok : w57.Has wt57 := by
  intro _
  norm_num [w57, IV.Has, IV.rd, IV.D, Ang.scale]
  constructor <;> linarith only [wt57_box.1, wt57_box.2]

def opp (A : Box) : Box := ⟨A.iv.neg, A.ok⟩
def cube (A : Box) : Box := A.sq * A

def saB (R U : Box) := opp (U / cube (R.sq - U.sq).nr)
def laB (R U : Box) := (num 1 + U) / cube (R.sq - (num 1 + U).sq).nr
def sdB (R U : Box) := opp (opp U / (R.sq - U.sq).nr)
def ldB (R U : Box) := opp (num 1 + U) / (R.sq - (num 1 + U).sq).nr

variable {R U : Box} {r u : ℝ}

lemma opp_ok (h : U.Has u) : (opp U).Has (-u) := fun H => (h H).neg
lemma cube_ok (h : U.Has u) : (cube U).Has (u^3) := by
  rw [show u ^ 3 = u ^ 2 * u by ring]
  exact h.sq.mul h

lemma saB_ok (g : R.Has r) (h : U.Has u) :
    (saB R U).Has ((curvaturePart u).sa r) :=
  opp_ok (h.div (cube_ok (g.sq.sub h.sq).nr))
lemma laB_ok (g : R.Has r) (h : U.Has u) :
    (laB R U).Has ((curvaturePart u).la r) :=
  (one.add h).div (cube_ok (g.sq.sub (one.add h).sq).nr)
lemma sdB_ok (g : R.Has r) (h : U.Has u) :
    (sdB R U).Has ((curvaturePart u).sd r) :=
  opp_ok ((opp_ok h).div (g.sq.sub h.sq).nr)
lemma ldB_ok (g : R.Has r) (h : U.Has u) :
    (ldB R U).Has ((curvaturePart u).ld r) :=
  (opp_ok (one.add h)).div (g.sq.sub (one.add h).sq).nr

def estimate (U : Box) : Box :=
  ((((w57 * saB (rad 57) U +
  (coeff 361436280) * saB (rad 58) U) +
  ((coeff 163219433) * saB (rad 70) U +
  (coeff 1244173606) * laB (rad 124) U)) +
  (((coeff 66099880) * laB (rad 125) U +
  w127 * laB (rad 127) U) +
  ((coeff 269370551) * laB (rad 128) U +
  ((coeff 349325112) * laB (rad 132) U +
  (coeff 3738938098) * sdB (rad 18) U)))) +
  ((((coeff 76935855) * sdB (rad 95) U +
  (coeff 191269751) * sdB (rad 97) U) +
  ((coeff (-239953142)) * sdB (rad 98) U +
  (coeff 32624977) * sdB (rad 99) U)) +
  (((coeff (-265679889)) * ldB (rad 105) U +
  (coeff 300520443) * ldB (rad 110) U) +
  ((coeff (-144343689)) * ldB (rad 112) U +
  ((coeff (-8279523065)) * ldB (rad 113) U +
  (coeff 13368422375) * ldB (rad 114) U)))))

lemma estimate_ok (h : U.Has u) : (estimate U).Has (curvatureF u) := by
  have h57 := w57_ok.mul (saB_ok (rad_ok 57) h)
  have h58 := (coeff_ok 361436280).mul (saB_ok (rad_ok 58) h)
  have h70 := (coeff_ok 163219433).mul (saB_ok (rad_ok 70) h)
  have h124 := (coeff_ok 1244173606).mul (laB_ok (rad_ok 124) h)
  have h125 := (coeff_ok 66099880).mul (laB_ok (rad_ok 125) h)
  have h127 := w127_ok.mul (laB_ok (rad_ok 127) h)
  have h128 := (coeff_ok 269370551).mul (laB_ok (rad_ok 128) h)
  have h132 := (coeff_ok 349325112).mul (laB_ok (rad_ok 132) h)
  have h18 := (coeff_ok 3738938098).mul (sdB_ok (rad_ok 18) h)
  have h95 := (coeff_ok 76935855).mul (sdB_ok (rad_ok 95) h)
  have h97 := (coeff_ok 191269751).mul (sdB_ok (rad_ok 97) h)
  have h98 := (coeff_ok (-239953142)).mul (sdB_ok (rad_ok 98) h)
  have h99 := (coeff_ok 32624977).mul (sdB_ok (rad_ok 99) h)
  have h105 := (coeff_ok (-265679889)).mul (ldB_ok (rad_ok 105) h)
  have h110 := (coeff_ok 300520443).mul (ldB_ok (rad_ok 110) h)
  have h112 := (coeff_ok (-144343689)).mul (ldB_ok (rad_ok 112) h)
  have h113 := (coeff_ok (-8279523065)).mul (ldB_ok (rad_ok 113) h)
  have h114 := (coeff_ok 13368422375).mul (ldB_ok (rad_ok 114) h)
  simpa only [Int.cast_ofNat, Int.cast_neg] using!
    ((((h57.add h58).add (h70.add h124)).add ((h125.add h127).add (h128.add (h132.add h18)))).add (((h95.add h97).add (h98.add h99)).add ((h105.add h110).add (h112.add (h113.add h114)))))

def certified (U : Box) : Bool :=
  (estimate U).ok && decide (1179580636000000 < (estimate U).iv.lo)

lemma certified_sound (h : U.Has u) (hc : certified U = true) :
    coupling < curvatureF u := by
  have hm : (IV.lit 1179580636000000).Has coupling := by
    norm_num [IV.Has, IV.lit, IV.rd, IV.D, Ang.scale, coupling]
  obtain ⟨hok, hp⟩ := Bool.and_eq_true_iff.mp hc
  exact hm.lt (estimate_ok h hok) (of_decide_eq_true hp)

def left : Box := ⟨⟨-50000000000000, -25000000000000⟩, true⟩
def middle : Box := ⟨⟨-25000000000000, 0⟩, true⟩
def right : Box := ⟨⟨0, 50000000000000⟩, true⟩

end Twelve.Inner
end

/-! ## InnerLocal -/
section
namespace Twelve
namespace Inner

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

private theorem left_pass : certified left = true := by decide +kernel
private theorem middle_pass : certified middle = true := by decide +kernel
private theorem right_pass : certified right = true := by decide +kernel

theorem curvature_bound (t : ℝ) (ht : |t| ≤ 1/200) : coupling < curvatureF t := by
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  rcases le_total t (-(1/400)) with ht'|ht'
  · apply certified_sound (U := left) _ left_pass
    intro _
    norm_num [left, IV.Has, IV.rd, IV.D, Ang.scale]
    constructor <;> linarith
  rcases le_total t 0 with ht''|ht''
  · apply certified_sound (U := middle) _ middle_pass
    intro _
    norm_num [middle, IV.Has, IV.rd, IV.D, Ang.scale]
    constructor <;> linarith
  · apply certified_sound (U := right) _ right_pass
    intro _
    norm_num [right, IV.Has, IV.rd, IV.D, Ang.scale]
    constructor <;> linarith

end Inner

theorem innerLocal (x y : ℝ) (hx : |x-1/2| ≤ 1/200) (hy : |y-1/2| ≤ 1/200) :
    priceB.score P ≤ priceB.score (xy x y) ∧
    (priceB.score (xy x y) = priceB.score P → xy x y = P) :=
  Inner.central_of_curvature Inner.curvature_bound x y hx hy

end Twelve
end

/-! ## OuterDefs -/
section
/- Along the outer circle put v = y - 1/2. Then x - 1/2 = u v.
We compute exact differences of the first derivatives from their values at zero.
The factors left after removing v are regular even at zero. -/

namespace Twelve.Outer
open Real
noncomputable section

abbrev Near (v : ℝ) : Prop := |v| ≤ 1/200
abbrev Large (r : ℝ) : Prop := 105/100 ≤ r ∧ r ≤ 132/100

def j (v : ℝ) : ℝ := √(5 - (1+v)^2)
def u (v : ℝ) : ℝ := j v - 1
def a (v : ℝ) : ℝ := (1+v) / j v

def hx (r v : ℝ) : ℝ := √(r^2 - u v ^ 2)
def hy (r v : ℝ) : ℝ := √(r^2 - v^2)
def s (r : ℝ) : ℝ := √(r^2 - 1)

def k (v : ℝ) : ℝ := (2+v) / (j v+2)
def q (v : ℝ) : ℝ := (1+k v/2) / j v
def d (r v : ℝ) : ℝ := k v * j v / (hx r v + s r)
def e (r v : ℝ) : ℝ := v / (hy r v + r)

def arcSlope (r v : ℝ) : ℝ := a v / hx r v - 1 / hy r v
def diskSlope (r v : ℝ) : ℝ := a v * (hx r v - v) + u v - hy r v
def arcBase (r : ℝ) : ℝ := 1 / (2 * s r) - 1 / r
def diskBase (r : ℝ) : ℝ := s r / 2 - r + 1
def arcDelta (r v : ℝ) : ℝ :=
  (q v - d r v / (2*s r)) / hx r v - e r v / (hy r v * r)
def diskDelta (r v : ℝ) : ℝ :=
  q v * (hx r v - v) + (d r v - 1) / 2 - k v + e r v

variable {v r : ℝ}

lemma j_sq_pos (hv : Near v) : 0 < 5 - (1+v)^2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hv
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]

lemma j_pos (hv : Near v) : 0 < j v := Real.sqrt_pos.mpr (j_sq_pos hv)

lemma j_sq (hv : Near v) : j v ^ 2 = 5 - (1+v)^2 := Real.sq_sqrt (j_sq_pos hv).le

lemma j_bounds (hv : Near v) : 1995/1000 ≤ j v ∧ j v ≤ 2005/1000 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hv
  constructor <;> nlinarith [j_sq hv, j_pos hv, mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]

lemma u_bounds (hv : Near v) : 995/1000 ≤ u v ∧ u v ≤ 1005/1000 := by
  unfold u
  constructor <;> linarith [(j_bounds hv).1, (j_bounds hv).2]

lemma lower_corner (hv : Near v) (hr : Large r) : u v ^ 2 + v^2 < r^2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hv
  obtain ⟨hl',hu'⟩ := u_bounds hv
  have hm := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)
  have hn := mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr hl')
  nlinarith [hr.1]

lemma upper_corner (hv : Near v) (hr : Large r) : r^2 < u v ^ 2 + (1+v)^2 := by
  obtain ⟨hl,hu⟩ := u_bounds hv
  have hm := mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hr.1)
  nlinarith [(abs_le.mp hv).1, hr.2]

lemma u_sq_lt (hv : Near v) (hr : Large r) : u v ^ 2 < r^2 :=
  lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg v)) (lower_corner hv hr)

lemma v_sq_lt (hv : Near v) (hr : Large r) : v^2 < r^2 :=
  lt_of_le_of_lt (le_add_of_nonneg_left (sq_nonneg (u v))) (lower_corner hv hr)

lemma r_pos (hr : Large r) : 0 < r := by linarith [hr.1]
lemma s_pos (hr : Large r) : 0 < s r := by
  apply Real.sqrt_pos.mpr
  nlinarith [hr.1]
lemma hx_pos (hv : Near v) (hr : Large r) : 0 < hx r v :=
  Real.sqrt_pos.mpr (sub_pos.mpr (u_sq_lt hv hr))
lemma hy_pos (hv : Near v) (hr : Large r) : 0 < hy r v :=
  Real.sqrt_pos.mpr (sub_pos.mpr (v_sq_lt hv hr))

lemma u_diff (hv : Near v) : u v - 1 = -k v * v := by
  have h : 0 < j v + 2 := by linarith [j_pos hv]
  unfold u k
  field_simp
  nlinarith [j_sq hv]

lemma a_diff (hv : Near v) : a v - 1/2 = q v * v := by
  have hj := j_pos hv
  have hd := u_diff hv
  unfold u at hd
  unfold a q
  field_simp
  linarith

lemma hx_diff (hv : Near v) (hr : Large r) : hx r v - s r = d r v * v := by
  have h := add_pos (hx_pos hv hr) (s_pos hr)
  have ha : hx r v ^ 2 = r^2 - u v ^ 2 := Real.sq_sqrt (sub_nonneg.mpr (u_sq_lt hv hr).le)
  have hb : s r ^ 2 = r^2 - 1 := Real.sq_sqrt (by nlinarith [hr.1])
  unfold d
  rw [div_mul_eq_mul_div, eq_div_iff h.ne']
  have hd := u_diff hv
  unfold u at ha hd
  linear_combination ha - hb - j v * hd

lemma hy_diff (hv : Near v) (hr : Large r) : hy r v - r = -e r v * v := by
  have h := add_pos (hy_pos hv hr) (r_pos hr)
  have ha : hy r v ^ 2 = r^2 - v^2 := Real.sq_sqrt (sub_nonneg.mpr (v_sq_lt hv hr).le)
  unfold e
  rw [← neg_div, div_mul_eq_mul_div, eq_div_iff h.ne']
  linear_combination ha

lemma arc_diff (hv : Near v) (hr : Large r) :
    arcSlope r v = arcBase r + v * arcDelta r v := by
  have hs := s_pos hr
  have hx' := hx_pos hv hr
  have hy' := hy_pos hv hr
  have hr' := r_pos hr
  have h₁ : a v / hx r v = 1 / (2 * s r) + v * ((q v - d r v / (2*s r)) / hx r v) := by
    field_simp
    linear_combination 2 * s r * a_diff hv - hx_diff hv hr
  have h₂ : 1 / hy r v = 1 / r + v * (e r v / (hy r v * r)) := by
    field_simp
    linear_combination -hy_diff hv hr
  unfold arcSlope arcBase arcDelta
  rw [h₁, h₂]
  ring

lemma disk_diff (hv : Near v) (hr : Large r) :
    diskSlope r v = diskBase r + v * diskDelta r v := by
  unfold diskSlope diskBase diskDelta
  linear_combination (hx r v - v) * a_diff hv + hx_diff hv hr / 2 + u_diff hv - hy_diff hv hr

end
end Twelve.Outer
end

/-! ## OuterCurve -/
section
/- Differentiate the weighted charge and use the exact choice of wt127
to cancel the constant term. -/

namespace Twelve.Outer
open Real
noncomputable section

def arcMass (r v : ℝ) : ℝ := π/2 - arcsin (u v/r) - arcsin (v/r)
def diskMass (r v : ℝ) : ℝ := r^2*π/4 - primitive (u v) r - primitive v r + u v*v

def comb (f g : ℝ → ℝ) : ℝ :=
  (1244173606/10000000000) * f (124/100) +
  (66099880/10000000000) * f (125/100) +
  (269370551/10000000000) * f (128/100) +
  (349325112/10000000000) * f (132/100) +
  (-265679889/10000000000) * g (105/100) +
  (300520443/10000000000) * g (110/100) +
  (-144343689/10000000000) * g (112/100) +
  (-8279523065/10000000000) * g (113/100) +
  (13368422375/10000000000) * g (114/100) +
  wt127 * f (127/100)

def G (v : ℝ) : ℝ := comb (fun r => arcMass r v) (fun r => diskMass r v)
def delta (v : ℝ) : ℝ := comb (fun r => arcDelta r v) (fun r => diskDelta r v)

variable {v r : ℝ}

lemma u_deriv (hv : Near v) : HasDerivAt u (-a v) v := by
  have hd := (((((hasDerivAt_id' v).const_add 1).pow 2).const_sub 5).sqrt
    (j_sq_pos hv).ne').sub_const 1
  simp only [Pi.pow_apply] at hd
  convert (config := {preTransparency := .default, postTransparency := .default}) hd using 1
  unfold a j
  ring

lemma arc_deriv (hv : Near v) (hr : Large r) : HasDerivAt (arcMass r) (arcSlope r v) v := by
  have ha := (Inner.asin_deriv (r_pos hr) (u_sq_lt hv hr)).comp v (u_deriv hv)
  have hb := Inner.asin_deriv (r_pos hr) (v_sq_lt hv hr)
  convert (config := {preTransparency := .default, postTransparency := .default}) (ha.const_sub (π/2)).sub hb using 1
  unfold arcSlope hx hy
  ring

lemma disk_deriv (hv : Near v) (hr : Large r) : HasDerivAt (diskMass r) (diskSlope r v) v := by
  have ha := (Inner.primitive_deriv (r_pos hr) (u_sq_lt hv hr)).comp v (u_deriv hv)
  have hb := Inner.primitive_deriv (r_pos hr) (v_sq_lt hv hr)
  convert (config := {preTransparency := .default, postTransparency := .default}) ((ha.const_sub (r^2*π/4)).sub hb).add ((u_deriv hv).mul (hasDerivAt_id' v)) using 1
  unfold diskSlope hx hy
  ring

lemma stationary : comb arcBase diskBase = 0 := by
  have hn : arcBase (127/100) ≠ 0 := by
    unfold arcBase s
    rw [show ∀ z : ℝ, 1/(2*z) = 1/2*(1/z) by intro z; ring]
    exact ne_of_lt (by linarith [inv127.2])
  have cancel (z w : ℝ) (hw : w ≠ 0) : z + z / (-w) * w = 0 := by
    field_simp
    ring
  unfold comb wt127
  exact cancel _ _ hn

set_option maxHeartbeats 1800000 in
lemma comb_diff (hv : Near v) :
    comb (fun r => arcSlope r v) (fun r => diskSlope r v) = v * delta v := by
  calc
    _ = comb arcBase diskBase + v * delta v := by
      simp only [delta, comb]
      rw [arc_diff hv (r := 124/100) (by constructor <;> norm_num),
      arc_diff hv (r := 125/100) (by constructor <;> norm_num),
      arc_diff hv (r := 128/100) (by constructor <;> norm_num),
      arc_diff hv (r := 132/100) (by constructor <;> norm_num),
      disk_diff hv (r := 105/100) (by constructor <;> norm_num),
      disk_diff hv (r := 110/100) (by constructor <;> norm_num),
      disk_diff hv (r := 112/100) (by constructor <;> norm_num),
      disk_diff hv (r := 113/100) (by constructor <;> norm_num),
      disk_diff hv (r := 114/100) (by constructor <;> norm_num),
      arc_diff hv (r := 127/100) (by constructor <;> norm_num)]
      ring
    _ = _ := by rw [stationary, zero_add]

set_option maxHeartbeats 1800000 in
lemma G_deriv (hv : Near v) : HasDerivAt G (v * delta v) v := by
  rw [← comb_diff hv]
  have h124 := (arc_deriv hv (r := 124/100) (by constructor <;> norm_num)).const_mul
    (1244173606/10000000000)
  have h125 := (arc_deriv hv (r := 125/100) (by constructor <;> norm_num)).const_mul
    (66099880/10000000000)
  have h128 := (arc_deriv hv (r := 128/100) (by constructor <;> norm_num)).const_mul
    (269370551/10000000000)
  have h132 := (arc_deriv hv (r := 132/100) (by constructor <;> norm_num)).const_mul
    (349325112/10000000000)
  have h105 := (disk_deriv hv (r := 105/100) (by constructor <;> norm_num)).const_mul
    (-265679889/10000000000)
  have h110 := (disk_deriv hv (r := 110/100) (by constructor <;> norm_num)).const_mul
    (300520443/10000000000)
  have h112 := (disk_deriv hv (r := 112/100) (by constructor <;> norm_num)).const_mul
    (-144343689/10000000000)
  have h113 := (disk_deriv hv (r := 113/100) (by constructor <;> norm_num)).const_mul
    (-8279523065/10000000000)
  have h114 := (disk_deriv hv (r := 114/100) (by constructor <;> norm_num)).const_mul
    (13368422375/10000000000)
  have h127 := (arc_deriv hv (r := 127/100) (by constructor <;> norm_num)).const_mul
    wt127
  exact (((((((((h124.add h125).add h128).add h132).add h105).add h110).add h112).add h113).add h114).add h127)

end
end Twelve.Outer
end

/-! ## OuterMass -/
section
/- On the short arc around T, all four corners retain their regimes
for every radius that occurs in priceB. -/

namespace Twelve.Outer
open Real _root_.Twelve.Inner
noncomputable section

def curve (v : ℝ) : Square := xy (u v + 1/2) (v + 1/2)

variable {r v : ℝ}

lemma corners (K : ℝ → ℝ → ℝ) (v : ℝ) :
    diff4 K (curve v).a (curve v).b =
      K (u v+1) (1+v) + K (u v) v - K (u v) (1+v) - K (u v+1) v := by
  simp only [diff4,curve,xy,add_sub_cancel_right]
  rw [show u v+1/2+1/2 = u v+1 by ring, show v+1/2+1/2 = 1+v by ring]

lemma arc_small (hv : Near v) (hr : 0 < r) (hu : r ≤ 99/100) :
    angular (curve v) r = 0 := by
  have h : r ≤ u v := by linarith [(u_bounds hv).1]
  have h' : r ≤ u v + 1 := by linarith
  rw [angular_formula _ hr, corners, cap_right hr h', cap_right hr h, cap_right hr h,
    cap_right hr h']
  ring

lemma disk_small (hv : Near v) (hr : 0 < r) (hu : r ≤ 99/100) :
    disk (curve v) r = 0 := by
  have h : r ≤ u v := by linarith [(u_bounds hv).1]
  have h' : r ≤ u v + 1 := by linarith
  rw [disk_formula hr.le, corners, disk_right hr h', disk_right hr h, disk_right hr h,
    disk_right hr h']
  ring

lemma arc_large (hv : Near v) (hr : Large r) : angular (curve v) r = arcMass r v := by
  have hp := r_pos hr
  have h : r ≤ u v + 1 := by linarith [(u_bounds hv).1, hr.2]
  have hu : 0 < u v := by linarith [(u_bounds hv).1]
  have hv' : 0 < 1+v := by linarith [(abs_le.mp hv).1]
  rw [angular_formula _ hp, corners, cap_right hp h, cap_inside hp (lower_corner hv hr).le,
    cap_outside hp hu hv' (upper_corner hv hr), cap_right hp h]
  unfold arcMass
  ring

lemma disk_large (hv : Near v) (hr : Large r) : disk (curve v) r = diskMass r v := by
  have hp := r_pos hr
  have h : r ≤ u v + 1 := by linarith [(u_bounds hv).1, hr.2]
  have hu : 0 < u v := by linarith [(u_bounds hv).1]
  have hv' : 0 < 1+v := by linarith [(abs_le.mp hv).1]
  rw [disk_formula hp.le, corners, disk_right hp h, disk_inside hp (lower_corner hv hr).le,
    disk_outside hp hu hv' (upper_corner hv hr), disk_right hp h]
  unfold diskMass
  ring

set_option maxHeartbeats 1800000 in
lemma score_eq (hv : Near v) : priceB.score (curve v) = G v := by
  have hz : disk (curve v) (0/100) = 0 := by simp [disk]
  have hw : 0 < wt127 := by linarith [wt127_box.1]
  simp only [priceB, Charge.add, Charge.scale, Charge.arc, Charge.band, abs_of_pos hw, hz]
  rw [arc_small hv (r := 58/100) (by norm_num) (by norm_num),
    arc_small hv (r := 70/100) (by norm_num) (by norm_num),
    arc_small hv (r := 57/100) (by norm_num) (by norm_num),
    disk_small hv (r := 18/100) (by norm_num) (by norm_num),
    disk_small hv (r := 95/100) (by norm_num) (by norm_num),
    disk_small hv (r := 97/100) (by norm_num) (by norm_num),
    disk_small hv (r := 98/100) (by norm_num) (by norm_num),
    disk_small hv (r := 99/100) (by norm_num) (by norm_num)]
  rw [arc_large hv (r := 124/100) (by constructor <;> norm_num),
    arc_large hv (r := 125/100) (by constructor <;> norm_num),
    arc_large hv (r := 128/100) (by constructor <;> norm_num),
    arc_large hv (r := 132/100) (by constructor <;> norm_num),
    disk_large hv (r := 105/100) (by constructor <;> norm_num),
    disk_large hv (r := 110/100) (by constructor <;> norm_num),
    disk_large hv (r := 112/100) (by constructor <;> norm_num),
    disk_large hv (r := 113/100) (by constructor <;> norm_num),
    disk_large hv (r := 114/100) (by constructor <;> norm_num),
    arc_large hv (r := 127/100) (by constructor <;> norm_num)]
  simp only [G, comb]
  ring

end
end Twelve.Outer
end

/-! ## OuterInterval -/
section
/- Interval bounds on the derivative difference quotients. -/

namespace Twelve.Outer.Box
open Real

def jb (V : Box) := (num 5 - (num 1 + V).sq).nr
def ub (V : Box) := jb V - num 1
def xb (R V : Box) := (R.sq - (ub V).sq).nr
def yb (R V : Box) := (R.sq - V.sq).nr
def sb (R : Box) := (R.sq - num 1).nr
def kb (V : Box) := (num 2 + V) / (jb V + num 2)
def qb (V : Box) := (num 1 + kb V / num 2) / jb V
def db (R V : Box) := kb V * jb V / (xb R V + sb R)
def eb (R V : Box) := V / (yb R V + R)
def arc (R V : Box) :=
  (qb V - db R V / (num 2 * sb R)) / xb R V - eb R V / (yb R V * R)
def disk (R V : Box) :=
  qb V * (xb R V - V) + (db R V - num 1) / num 2 - kb V + eb R V

variable {R V : Box} {r v : ℝ}
lemma Has.jb (h : V.Has v) : V.jb.Has (j v) := (five.sub (one.add h).sq).nr
lemma Has.ub (h : V.Has v) : V.ub.Has (u v) := h.jb.sub one
lemma Has.xb (g : R.Has r) (h : V.Has v) : (R.xb V).Has (hx r v) := (g.sq.sub h.ub.sq).nr
lemma Has.yb (g : R.Has r) (h : V.Has v) : (R.yb V).Has (hy r v) := (g.sq.sub h.sq).nr
lemma Has.sb (g : R.Has r) : R.sb.Has (s r) := (g.sq.sub one).nr
lemma Has.kb (h : V.Has v) : V.kb.Has (k v) := (two.add h).div (h.jb.add two)
lemma Has.qb (h : V.Has v) : V.qb.Has (q v) := (one.add (h.kb.div two)).div h.jb
lemma Has.db (g : R.Has r) (h : V.Has v) : (R.db V).Has (d r v) :=
  (h.kb.mul h.jb).div ((g.xb h).add g.sb)
lemma Has.eb (g : R.Has r) (h : V.Has v) : (R.eb V).Has (e r v) :=
  h.div ((g.yb h).add g)
lemma Has.arc (g : R.Has r) (h : V.Has v) : (R.arc V).Has (arcDelta r v) :=
  ((h.qb.sub ((g.db h).div (two.mul g.sb))).div (g.xb h)).sub
    ((g.eb h).div ((g.yb h).mul g))
lemma Has.disk (g : R.Has r) (h : V.Has v) : (R.disk V).Has (diskDelta r v) :=
  (((h.qb.mul ((g.xb h).sub h)).add (((g.db h).sub one).div two)).sub h.kb).add (g.eb h)

def total (V : Box) :=
  coeff 1244173606 * arc (rad 124) V +
  coeff 66099880 * arc (rad 125) V +
  coeff 269370551 * arc (rad 128) V +
  coeff 349325112 * arc (rad 132) V +
  coeff (-265679889) * disk (rad 105) V +
  coeff 300520443 * disk (rad 110) V +
  coeff (-144343689) * disk (rad 112) V +
  coeff (-8279523065) * disk (rad 113) V +
  coeff 13368422375 * disk (rad 114) V +
  w127 * arc (rad 127) V

lemma Has.total (h : V.Has v) : V.total.Has (delta v) := by
  have h124 := (coeff_ok 1244173606).mul ((rad_ok 124).arc h)
  have h125 := (coeff_ok 66099880).mul ((rad_ok 125).arc h)
  have h128 := (coeff_ok 269370551).mul ((rad_ok 128).arc h)
  have h132 := (coeff_ok 349325112).mul ((rad_ok 132).arc h)
  have h105 := (coeff_ok (-265679889)).mul ((rad_ok 105).disk h)
  have h110 := (coeff_ok 300520443).mul ((rad_ok 110).disk h)
  have h112 := (coeff_ok (-144343689)).mul ((rad_ok 112).disk h)
  have h113 := (coeff_ok (-8279523065)).mul ((rad_ok 113).disk h)
  have h114 := (coeff_ok 13368422375).mul ((rad_ok 114).disk h)
  have h127 := w127_ok.mul ((rad_ok 127).arc h)
  simpa only [Int.cast_ofNat, Int.cast_neg] using!
    (((((((((h124.add h125).add h128).add h132).add h105).add h110).add h112).add h113).add h114).add h127)

def bin (i : ℤ) : Box := ⟨⟨i * 25000000000000,(i+1) * 25000000000000⟩, true⟩

def good (V : Box) : Bool := V.total.ok && decide (0 < V.total.iv.lo)
lemma Has.pos (h : V.Has v) (hc : V.good = true) : 0 < delta v := by
  obtain ⟨hok,hp⟩ := Bool.and_eq_true_iff.mp hc
  exact (h.total hok).pos (of_decide_eq_true hp)

lemma bin_ok {i : ℤ} (hl : (i:ℝ)/400 ≤ v) (hu : v ≤ ((i:ℝ)+1)/400) :
    (bin i).Has v := by
  intro _
  norm_num [bin, IV.Has, IV.rd, IV.D, Ang.scale]
  constructor <;> linarith

end Twelve.Outer.Box
end

/-! ## OuterPositive -/
section
/- On each of four bins the interval computation gives a strictly
positive lower bound. The mean value theorem then gives a strict minimum. -/

namespace Twelve.Outer
open Box

set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

private lemma good₁ : (bin (-2)).good = true := by decide +kernel
private lemma good₂ : (bin (-1)).good = true := by decide +kernel
private lemma good₃ : (bin 0).good = true := by decide +kernel
private lemma good₄ : (bin 1).good = true := by decide +kernel

lemma delta_pos {v : ℝ} (hv : Near v) : 0 < delta v := by
  obtain ⟨hl,hu⟩ := abs_le.mp hv
  rcases le_total v (-1/400) with h₁ | h₁
  · exact (bin_ok (i := -2) (by norm_num; linarith) (by norm_num; linarith)).pos good₁
  rcases le_total v 0 with h₂ | h₂
  · exact (bin_ok (i := -1) (by norm_num; linarith) (by norm_num; linarith)).pos good₂
  rcases le_total v (1/400) with h₃ | h₃
  · exact (bin_ok (i := 0) (by norm_num; linarith) (by norm_num; linarith)).pos good₃
  · exact (bin_ok (i := 1) (by norm_num; linarith) (by norm_num; linarith)).pos good₄

lemma near_zero : Near 0 := by norm_num [Near]

lemma mvt {l r : ℝ} (hl : Near l) (hr : Near r) (hlt : l < r) :
    ∃ c ∈ Set.Ioo l r, 0 < delta c ∧ c * delta c = (G r - G l) / (r - l) := by
  have h (z : ℝ) (hz : z ∈ Set.Icc l r) : Near z := abs_le.mpr
    ⟨(abs_le.mp hl).1.trans hz.1, hz.2.trans (abs_le.mp hr).2⟩
  have hc : ContinuousOn G (Set.Icc l r) :=
    fun z hz => (G_deriv (h z hz)).continuousAt.continuousWithinAt
  obtain ⟨c,hc',he⟩ := exists_hasDerivAt_eq_slope G (fun z => z * delta z) hlt hc
    (fun z hz => G_deriv (h z (Set.Ioo_subset_Icc_self hz)))
  exact ⟨c,hc',delta_pos (h c (Set.Ioo_subset_Icc_self hc')),he⟩

lemma G_min {v : ℝ} (hv : Near v) (hne : v ≠ 0) : G 0 < G v := by
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨c,hc,hp,he⟩ := mvt hv near_zero h
    have hn := mul_neg_of_neg_of_pos hc.2 hp
    rw [he, div_lt_iff₀ (sub_pos.mpr h)] at hn
    linarith
  · obtain ⟨c,hc,hp,he⟩ := mvt near_zero hv h
    have hn := mul_pos hc.1 hp
    rw [he, lt_div_iff₀ (sub_pos.mpr h)] at hn
    linarith

end Twelve.Outer
end

/-! ## OuterLocal -/
section
namespace Twelve
open Real

namespace Outer

lemma curve_zero : curve 0 = T := by
  have hj : j 0 = 2 := by
    nlinarith [j_sq near_zero, j_pos near_zero]
  norm_num [curve,xy,u,hj,T]

lemma curve_eq (x y : ℝ) (hb : (x+1/2)^2+(y+1/2)^2=5) (hx : 0 ≤ x) :
    xy x y = curve (y-1/2) := by
  have hj : j (y-1/2) = x+1/2 := by
    unfold j
    rw [show 5 - (1 + (y-1/2))^2 = (x+1/2)^2 by linarith, Real.sqrt_sq (by linarith)]
  unfold curve u
  rw [hj, sub_add_cancel, show x+1/2-1+1/2=x by ring]

end Outer

open Outer

/- The B-score on the outer boundary has a strict local minimum at T. -/
theorem outerLocal (x y : ℝ) (hb : (x+1/2)^2+(y+1/2)^2=5) (hx : 0 ≤ x)
    (hy : |y-1/2| ≤ 1/200) :
    priceB.score T ≤ priceB.score (xy x y) ∧
    (priceB.score (xy x y) = priceB.score T → xy x y = T) := by
  rw [curve_eq x y hb hx, ← curve_zero, score_eq near_zero, score_eq hy]
  by_cases h : y - 1/2 = 0
  · rw [h]
    exact ⟨le_rfl, fun _ => rfl⟩
  · have hlt := G_min hy h
    exact ⟨hlt.le, fun he => (hlt.ne' he).elim⟩

end Twelve
end
end

-- BoundsProof.lean
section
/-! ## Rect -/
section
namespace Twelve.Ang
open Real

def Good (k r : ℕ) (x : ℝ) (e : Ends) : Prop :=
  uval k (width (pt r) (x-1/2)) ≤ e.low ∧
  (e.high:ℝ) ≤ uval k (width (pt r) (x+1/2))

lemma good_pos {k r l u : ℕ} (hr : 0 < r) {x : ℝ} (hx : pt l ≤ x) (hu : x ≤ pt u) :
    Good k r x (posE k r l u) := by
  constructor
  · apply wid_hi hr
    by_cases h : mid ≤ u
    · rw [pt_dist _ _ h,pt_mid]
      linarith
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),pt_zero]
      have hm := pt_mono (le_of_not_ge h)
      rw [pt_mid] at hm
      linarith
  · apply wid_lo hr
    left
    rw [pt_plus,pt_mid]
    linarith

lemma good_neg {k r u : ℕ} (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ pt u) :
    Good k r (-x) (negE k r u) := by
  constructor
  · have h : width (pt r) (-x-1/2) = 0 :=
      max_eq_right (arcsin_nonpos.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) (pt_nonneg r)))
    rw [h,uval_zero]
    simp [negE]
  · apply wid_lo hr
    rcases le_total u mid with h|h
    · left
      rw [pt_dist _ _ h,pt_mid]
      linarith
    · exact Or.inr (Nat.sub_eq_zero_of_le h)

lemma sub_est {a b c : ℕ} (hp : 0 < c) (h : c ≤ a-b) : (c:ℝ) ≤ (a:ℝ)-b := by
  have h' : c + b ≤ a := by omega
  rw [le_sub_iff_add_le]
  exact_mod_cast h'

lemma oneQ_sound {k r : ℕ} {x y : ℝ} {a b : Ends} (hr : 0 < r)
    (ha : Good k r x a) (hb : Good k r y b) :
    (oneQ k a b:ℝ) ≤ uval k (sector (pt r) x y) := by
  rw [sector_value (pt_pos hr),upperEnd,lower,uval_max,uval_zero,uval_sub,
      uval_min,uval_max,uval_sub,uval_sub,uval_half]
  rcases Nat.eq_zero_or_pos (oneQ k a b) with hz|hp
  · rw [hz,Nat.cast_zero]
    exact le_max_right _ _
  apply le_max_of_le_left
  have le1 := sub_est hp (show oneQ k a b ≤ a.high+b.high-2^k from
    (min_le_left _ _).trans (min_le_left _ _))
  have le2 := sub_est hp (show oneQ k a b ≤ 2^k-(a.low+b.low) from
    (min_le_left _ _).trans (min_le_right _ _))
  have le3 := sub_est hp (show oneQ k a b ≤ a.high-a.low from
    (min_le_right _ _).trans (min_le_left _ _))
  have le4 := sub_est hp (show oneQ k a b ≤ b.high-b.low from
    (min_le_right _ _).trans (min_le_right _ _))
  simp only [Nat.cast_add] at le1 le2
  rw [le_sub_iff_add_le,le_min_iff,← le_sub_iff_add_le',← le_sub_iff_add_le',
      max_le_iff,max_le_iff]
  have ⟨h1,h2⟩ := ha
  have ⟨h3,h4⟩ := hb
  constructor <;> constructor <;> linarith

lemma rect_sound {k r l u v w : ℕ} (hr : 0 < r) {x y : ℝ}
    (h1 : pt l ≤ x) (h2 : x ≤ pt u) (h3 : pt v ≤ y) (h4 : y ≤ pt w) :
    (rectScore k r l u v w : ℝ) ≤ uval k (angular ⟨x,y,0⟩ (pt r)) := by
  have a := good_pos (k:=k) hr h1 h2
  have b := good_pos (k:=k) hr h3 h4
  have c := good_neg (k:=k) hr ((pt_nonneg l).trans h1) h2
  have d := good_neg (k:=k) hr ((pt_nonneg v).trans h3) h4
  simp only [rectScore,Nat.cast_add,quarters,uval_add]
  exact add_le_add (oneQ_sound hr a b) (add_le_add (oneQ_sound hr b c)
    (add_le_add (oneQ_sound hr c d) (oneQ_sound hr d a)))
end Twelve.Ang
end

/-! ## First -/
section
namespace Twelve.Ang
open Real

lemma ray_bound {k l u v w : ℕ} {x y : ℝ}
    (h1 : pt l ≤ x) (h2 : x ≤ pt u) (h3 : pt v ≤ y) (h4 : y ≤ pt w)
    (j : ℕ) (hj : 0 < j) :
    (rectScore k (j*unit) l u v w : ℝ) * (π/2) ≤ (2:ℝ)^k * angular (xy x y) (j/100) := by
  have hh := rect_sound (k:=k) (Nat.mul_pos hj (by norm_num [unit] : 0 < unit)) h1 h2 h3 h4
  have hp : pt (j*unit) = (j:ℝ)/100 := by
    unfold pt unit scale
    push_cast
    ring
  rw [hp,uval] at hh
  exact (le_div_iff₀ pi_div_two_pos).mp hh

set_option maxHeartbeats 2500000
theorem evalA_bound {k l u v w : ℕ} {x y : ℝ}
    (h1 : pt l ≤ x) (h2 : x ≤ pt u) (h3 : pt v ≤ y) (h4 : y ≤ pt w) :
    (evalA k l u v w : ℝ) * (π/2) ≤ 10000000000 * (2:ℝ)^k * priceA.score (xy x y) := by
  have h := ray_bound (k:=k) h1 h2 h3 h4
  simp only [priceA,Charge.add,Charge.scale,Charge.arc,evalA,Nat.cast_add,Nat.cast_mul]
  have h20 := h 20 (by decide)
  have h44 := h 44 (by decide)
  have h54 := h 54 (by decide)
  have h56 := h 56 (by decide)
  have h123 := h 123 (by decide)
  have h128 := h 128 (by decide)
  have h136 := h 136 (by decide)
  have h140 := h 140 (by decide)
  have h144 := h 144 (by decide)
  have h149 := h 149 (by decide)
  have h154 := h 154 (by decide)
  have h160 := h 160 (by decide)
  have h166 := h 166 (by decide)
  push_cast at *
  linarith only [h20,h44,h54,h56,h123,h128,h136,h140,h144,h149,h154,h160,h166]

lemma budgetA : priceA.budget + extraMass = 2*π*(119147753785/10000000000) := by
  simp only [priceA,Charge.add,Charge.scale,Charge.arc,extraMass]
  ring

def hasA (x y : ℝ) := (priceA.budget + extraMass)/12 <
  priceA.score (xy x y) + extraMass/3 * flag (xy x y)

lemma norm_pt {u w : ℕ} (h : u*u + w*w ≤ scale*scale) :
    pt u ^ 2 + pt w ^ 2 ≤ 1 := by
  have hp : (0:ℝ) < scale := by norm_num [scale]
  have hc : (u:ℝ)*u + (w:ℝ)*w ≤ (scale:ℝ)*scale := by exact_mod_cast h
  unfold pt
  field_simp
  linarith

theorem safeA_sound {k l u v w : ℕ} {x y : ℝ}
    (h1 : pt l ≤ x) (h2 : x ≤ pt u) (h3 : pt v ≤ y) (h4 : y ≤ pt w)
    (test : safeA k l u v w = true) : hasA x y := by
  have he := evalA_bound (k:=k) h1 h2 h3 h4
  have hx := (pt_nonneg l).trans h1
  have hy := (pt_nonneg v).trans h3
  have hp : 0 < 10000000000 * (2:ℝ)^k := by positivity
  unfold hasA
  rw [budgetA]
  apply lt_of_mul_lt_mul_left _ hp.le
  unfold safeA at test
  rw [decide_eq_true_eq] at test
  split at test
  · next h =>
    have hi : (xy x y).inner :=
      (add_le_add (pow_le_pow_left₀ hx h2 2) (pow_le_pow_left₀ hy h4 2)).trans (norm_pt h)
    have hc : (119147753785:ℝ) * 2^k < 3 * (evalA k l u v w:ℝ) + 4 * 14668361034 * 2^k :=
      by exact_mod_cast test
    rw [flag,ite_eq_left hi,extraMass]
    linarith only [he,mul_lt_mul_of_pos_right hc pi_div_two_pos]
  · next h =>
    have hc : (119147753785:ℝ) * 2^k < 3 * (evalA k l u v w:ℝ) := by
      rw [add_zero] at test
      exact_mod_cast test
    have hv : 0 ≤ (10000000000 * (2:ℝ)^k) * (extraMass/3 * flag (xy x y)) :=
      mul_nonneg hp.le (mul_nonneg (div_nonneg extraMass_pos.le (by norm_num))
        (by unfold flag; split <;> norm_num))
    linarith only [he,mul_lt_mul_of_pos_right hc pi_div_two_pos,hv]
end Twelve.Ang
end

/-! ## Cover -/
section
namespace Twelve.Ang

def Box.has (B : Box) (x y : ℝ) : Prop := pt B.l ≤ x ∧ x ≤ pt B.u ∧ pt B.v ≤ y ∧ y ≤ pt B.w

theorem root_mem {x y : ℝ} (h : zone x y) : root.has x y := by
  have ⟨hy,hx,hb⟩ := h
  norm_num [Box.has,root,unit,pt,scale]
  refine ⟨hy.trans hx,?_,hy,?_⟩
  · nlinarith
  · nlinarith

theorem outside_sound {x y : ℝ} {B : Box} (h : zone x y) (hm : B.has x y)
    (ho : outside B = true) : False := by
  obtain ⟨hl,hu,hv,hw⟩ := hm
  rw [outside,decide_eq_true_eq] at ho
  obtain ⟨hy,hx,hb⟩ := h
  have hp : (0:ℝ) < scale := by norm_num [scale]
  rcases ho with ht|ht
  · have hh : pt B.u < pt B.v := div_lt_div_of_pos_right (by exact_mod_cast ht) hp
    linarith
  · have h' : 5 < pt (B.l+mid)^2 + pt (B.v+mid)^2 := by
      have hc : (5:ℝ)*scale*scale < ((B.l+mid:ℕ):ℝ)*((B.l+mid:ℕ):ℝ)+
          ((B.v+mid:ℕ):ℝ)*((B.v+mid:ℕ):ℝ) := by exact_mod_cast ht
      unfold pt
      field_simp
      linarith
    rw [pt_plus,pt_plus,pt_mid] at h'
    exact (not_lt_of_ge hb) (h'.trans_le (add_le_add
      (pow_le_pow_left₀ (add_nonneg (pt_nonneg _) (by norm_num)) (add_le_add hl (le_refl ((1:ℝ)/2))) 2)
      (pow_le_pow_left₀ (add_nonneg (pt_nonneg _) (by norm_num)) (add_le_add hv (le_refl ((1:ℝ)/2))) 2)))

theorem split_mem {x y : ℝ} {B : Box} (hm : B.has x y) :
    (left B).has x y ∨ (right B).has x y := by
  obtain ⟨hl,hu,hv,hw⟩ := hm
  unfold left right
  split
  · rcases le_total x (pt ((B.l+B.u)/2)) with h|h
    · exact Or.inl ⟨hl,h,hv,hw⟩
    · exact Or.inr ⟨h,hu,hv,hw⟩
  · rcases le_total y (pt ((B.v+B.w)/2)) with h|h
    · exact Or.inl ⟨hl,hu,hv,h⟩
    · exact Or.inr ⟨hl,hu,h,hw⟩

def Covers (p : ℝ → ℝ → Prop) (B : Box) := ∀ x y, zone x y → B.has x y → p x y

theorem glue {p : ℝ → ℝ → Prop} {B : Box} (hl : Covers p (left B))
    (hr : Covers p (right B)) : Covers p B := by
  intro x y h hm
  exact (split_mem hm).elim (hl x y h) (hr x y h)

theorem visit_sound {p : ℝ → ℝ → Prop} {f : Box → Bool} (test : ∀ B, f B = true → Covers p B)
    {n : ℕ} {B : Box} (ok : visit f n B = true) : Covers p B := by
  induction n generalizing B with
  | zero =>
    rw [visit,Bool.or_eq_true] at ok
    exact ok.elim (fun h _ _ hz hm => (outside_sound hz hm h).elim) (test B)
  | succ n ih =>
    rw [visit,Bool.or_eq_true,Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with (h|h)|⟨a,b⟩
    · exact fun _ _ hz hm => (outside_sound hz hm h).elim
    · exact test B h
    · exact glue (ih a) (ih b)

theorem nodeA_sound (B : Box) (h : nodeA B = true) : Covers hasA B :=
  fun _ _ _ hm => safeA_sound hm.1 hm.2.1 hm.2.2.1 hm.2.2.2 h

theorem first_of_cover (h : Covers hasA root) : FirstTest :=
  fun x y hz => h x y hz (root_mem hz)
end Twelve.Ang
end

/-! ## Affine -/
section
namespace Twelve
open Set

/- A first-order enclosure. Both free variables range over [-1,1]. -/

namespace AF
structure Param where
  u : ℝ
  v : ℝ
  hu : |u| ≤ 1
  hv : |v| ≤ 1

def Has (A : AF) (p : Param) (x : ℝ) : Prop :=
  ∃ a b c : ℝ, A.c.Has a ∧ A.dx.Has b ∧ A.dy.Has c ∧ x = a+b*p.u+c*p.v

variable {p : Param} {A B : AF} {x y : ℝ}

lemma const_ok {C : IV} (hc : C.Has x) : (const C).Has p x :=
  ⟨x,0,0,hc,IV.zero,IV.zero,by ring⟩
lemma Has.add (h : A.Has p x) (g : B.Has p y) : (A.add B).Has p (x+y) := by
  rcases h with ⟨a,b,c,ha,hb,hc,rfl⟩
  rcases g with ⟨d,e,f,hd,he,hf,rfl⟩
  exact ⟨_,_,_,ha.add hd,hb.add he,hc.add hf,by ring⟩
lemma Has.neg (h : A.Has p x) : A.neg.Has p (-x) := by
  rcases h with ⟨a,b,c,ha,hb,hc,rfl⟩
  exact ⟨_,_,_,ha.neg,hb.neg,hc.neg,by ring⟩
lemma Has.sub (h : A.Has p x) (g : B.Has p y) : (A.sub B).Has p (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg
lemma Has.left (h : A.Has p x) (B : AF) : (A.join B).Has p x := by
  rcases h with ⟨a,b,c,ha,hb,hc,rfl⟩
  exact ⟨_,_,_,ha.left B.c,hb.left B.dx,hc.left B.dy,rfl⟩
lemma Has.right (A : AF) (h : B.Has p y) : (A.join B).Has p y := by
  rcases h with ⟨a,b,c,ha,hb,hc,rfl⟩
  exact ⟨_,_,_,ha.right A.c,hb.right A.dx,hc.right A.dy,rfl⟩
lemma Has.weight {W : IV} (hw : W.Has y) (h : A.Has p x) : (AF.weight W A).Has p (y*x) := by
  rcases h with ⟨a,b,c,ha,hb,hc,rfl⟩
  exact ⟨_,_,_,hw.mul ha,hw.mul hb,hw.mul hc,by ring⟩

lemma spread_bound {W : IV} (h : W.Has x) (hy : |y| ≤ 1) :
    |x*y| ≤ IV.rd (spread W) := by
  rw [abs_mul]
  apply le_trans (mul_le_of_le_one_right (abs_nonneg x) hy)
  rw [abs_le]
  have hl := IV.rd_mono (le_max_left (-W.lo) W.hi)
  rw [IV.rd_neg] at hl
  exact ⟨le_trans (neg_le.mp hl) h.1, h.2.trans (IV.rd_mono (le_max_right _ _))⟩

lemma range_aux {a b c u v : ℝ} (ha : A.c.Has a) (hb : A.dx.Has b) (hc : A.dy.Has c)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    A.range.Has (a+b*u+c*v) := by
  have ⟨h1,h2⟩ := abs_le.mp (spread_bound hb hu)
  have ⟨h3,h4⟩ := abs_le.mp (spread_bound hc hv)
  simp only [IV.Has,range,sub_eq_add_neg,IV.rd_add,IV.rd_neg]
  constructor <;> linarith [ha.1,ha.2]

lemma Has.range (h : A.Has p x) : A.range.Has x := by
  rcases h with ⟨a,b,c,ha,hb,hc,rfl⟩
  exact range_aux ha hb hc p.hu p.hv
lemma Has.mul (h : A.Has p x) (g : B.Has p y) : (A.mul B).Has p (x*y) := by
  have gy := g.range
  rcases h with ⟨a,b,c,ha,hb,hc,rfl⟩
  rcases g with ⟨d,e,f,hd,he,hf,rfl⟩
  exact ⟨_,_,_,ha.mul hd,(hb.mul gy).add (ha.mul he),(hc.mul gy).add (ha.mul hf),by ring⟩
lemma Has.sq (h : A.Has p x) : A.sq.Has p (x^2) := by rw [pow_two]; exact h.mul h

lemma secant {X Y : IV} {f d : ℝ → ℝ} (hx : X.Has x) (hy : X.Has y)
    (hd : ∀ z, X.Has z → HasDerivAt f (d z) z ∧ Y.Has (d z)) :
    ∃ m, Y.Has m ∧ f y - f x = m * (y-x) := by
  have forward {s t : ℝ} (hs : X.Has s) (ht : X.Has t) (hst : s < t) :
      ∃ m, Y.Has m ∧ f t - f s = m*(t-s) := by
    have hw (z : ℝ) (hz : z ∈ Icc s t) := hd z ⟨hs.1.trans hz.1,hz.2.trans ht.2⟩
    obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_slope f d hst
      (fun z hz => (hw z hz).1.continuousAt.continuousWithinAt)
      (fun z hz => (hw z (Ioo_subset_Icc_self hz)).1)
    exact ⟨d z,(hw z (Ioo_subset_Icc_self hz)).2,(eq_div_iff (sub_ne_zero.mpr hst.ne')).mp e |>.symm⟩
  rcases lt_trichotomy x y with h|h|h
  · exact forward hx hy h
  · exact ⟨_,(hd x hx).2,by rw [h]; ring⟩
  · obtain ⟨m,hm,he⟩ := forward hy hx h
    exact ⟨m,hm,by linarith⟩

lemma Has.lift {V Y : IV} {f d : ℝ → ℝ} (h : A.Has p x)
    (hv : ∀ z, A.c.Has z → V.Has (f z))
    (hd : ∀ z, A.range.Has z → HasDerivAt f (d z) z ∧ Y.Has (d z)) :
    (A.lift V Y).Has p (f x) := by
  have hx := h.range
  rcases h with ⟨a,b,c,ha,hb,hc,he⟩
  have ha' : A.range.Has a := by
    simpa using (range_aux (A:=A) ha hb hc (by norm_num : |(0:ℝ)| ≤ 1) (by norm_num : |(0:ℝ)| ≤ 1))
  obtain ⟨m,hm,eq⟩ := secant ha' hx hd
  exact ⟨_,_,_,hv _ ha,hm.mul hb,hm.mul hc,by rw [he] at eq ⊢; linarith only [eq]⟩
end AF
end Twelve
end

/-! ## FastRoot -/
section
/- Kernel-computable proposals for the fixed-point square root.
Every accepted value is certified by two integer inequalities.
A proposal can only affect evaluation time, never the interval endpoints. -/

namespace Twelve.IV

private theorem checkedSqrt_eq (n z : ℕ) : checkedSqrt n z = n.sqrt := by
  unfold checkedSqrt
  split
  · rename_i h
    split
    · rename_i h'
      exact le_antisymm (Nat.le_sqrt.mpr h) (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr h'))
    · rfl
  · rename_i h
    split
    · rename_i h'
      have hu : n.sqrt < z := Nat.sqrt_lt.mpr (lt_of_not_ge h)
      exact le_antisymm (Nat.le_sqrt.mpr h') (by omega)
    · rfl

theorem fastRtN_eq (a : ℤ) : fastRtN a = rtN a := by
  simp only [fastRtN, checkedSqrt_eq, rtN]

theorem fastRoot_eq (A : IV) : A.fastRoot = A.root := by
  simp only [fastRoot, fastRtN_eq, root]

lemma Has.fastSqrt {A : IV} {x : ℝ} (h : A.Has x) : A.fastRoot.Has (Real.sqrt x) := by
  rw [fastRoot_eq]
  exact h.sqrt

end Twelve.IV
end

/-! ## AFInputs -/
section
/- Input boxes and the outer circle in affine coordinates. For a box with
odd width we round its midpoint down and its radius up by half a grid unit.
On the positive branch we use the difference of squares to compute the
secant slope, keeping the same two parameters as the input. -/

namespace Twelve.AF
open Real Ang

private lemma grid_ok (n : ℕ) : (IV.lit n).Has (pt n) := by
  simpa [IV.rd,IV.D,pt] using IV.lit_ok n

private lemma axis_ok {l h : ℕ} {x : ℝ} (hx : pt l ≤ x ∧ x ≤ pt h) :
    ∃ u : ℝ, |u| ≤ 1 ∧ x = pt (inputMid l h) + pt (inputRadius l h)*u := by
  have h₁ : pt h ≤ pt (inputMid l h) + pt (inputRadius l h) := by
    rw [← pt_plus]
    exact pt_mono (by unfold inputMid inputRadius; omega)
  have h₂ : pt (inputMid l h) ≤ pt l + pt (inputRadius l h) := by
    rw [← pt_plus]
    exact pt_mono (by unfold inputMid inputRadius; omega)
  rcases (pt_nonneg (inputRadius l h)).eq_or_lt with hr | hr
  · exact ⟨0,by norm_num,by linarith [hx.1,hx.2]⟩
  refine ⟨(x - pt (inputMid l h))/pt (inputRadius l h), abs_le.mpr ⟨?_,?_⟩,?_⟩
  · rw [le_div_iff₀ hr]
    linarith [hx.1]
  · rw [div_le_iff₀ hr]
    linarith [hx.2]
  · rw [mul_div_cancel₀ _ hr.ne']
    ring

lemma box_ok {l h v w : ℕ} {x y : ℝ} (hx : pt l ≤ x ∧ x ≤ pt h)
    (hy : pt v ≤ y ∧ y ≤ pt w) :
    ∃ p : Param, (vx l h).Has p x ∧ (vy v w).Has p y := by
  obtain ⟨a,ha,ex⟩ := axis_ok hx
  obtain ⟨b,hb,ey⟩ := axis_ok hy
  refine ⟨⟨a,b,ha,hb⟩, ?_, ?_⟩
  · exact ⟨_,_,_,grid_ok (inputMid l h), grid_ok (inputRadius l h), IV.zero, by simpa using ex⟩
  · exact ⟨_,_,_,grid_ok (inputMid v w), IV.zero, grid_ok (inputRadius v w), by simpa using ey⟩

private lemma curveHalf_ok : curveHalf.Has (1/2) := by
  rw [← pt_mid]
  exact grid_ok mid

private lemma curveHeight_ok {I : IV} {t : ℝ} (h : I.Has t) :
    (curveHeight I).Has (√(5-(t+1/2)^2)) := by
  have h5 : (IV.num 5).Has 5 := by simpa using IV.num_ok 5
  exact (h5.sub (h.add curveHalf_ok).sq).fastSqrt

private lemma curveHeight_lo (I : IV) : 0 ≤ (curveHeight I).lo := by
  rw [curveHeight, IV.fastRoot_eq]
  exact Int.natCast_nonneg _

private lemma curve_secant {y a : ℝ} (hy : 0 < √(5-(y+1/2)^2))
    (ha : 0 < √(5-(a+1/2)^2)) :
    √(5-(y+1/2)^2) - √(5-(a+1/2)^2) =
      (-(y+1/2+(a+1/2))/(√(5-(y+1/2)^2) + √(5-(a+1/2)^2)))*(y-a) := by
  rw [div_mul_eq_mul_div, eq_div_iff (add_pos hy ha).ne']
  linear_combination Real.sq_sqrt (Real.sqrt_pos.mp hy).le - Real.sq_sqrt (Real.sqrt_pos.mp ha).le

lemma Has.curve {Y : AF} {p : Param} {y : ℝ} (hy : Y.Has p y) :
    (curve Y).Has p (√(5-(y+1/2)^2)-1/2) := by
  have hR := hy.range
  have hH := curveHeight_ok hR
  unfold AF.curve
  dsimp only
  split
  · rename_i hpos
    rcases hy with ⟨a,b,c,ha,hb,hc,he⟩
    have ha' : Y.range.Has a := by
      simpa using (range_aux (A := Y) ha hb hc (by norm_num : |(0:ℝ)| ≤ 1)
        (by norm_num : |(0:ℝ)| ≤ 1))
    have hC := curveHeight_ok ha
    have eq := curve_secant (hH.pos hpos) ((curveHeight_ok ha').pos hpos)
    have hden : 0 < ((curveHeight Y.range).plus (curveHeight Y.c)).lo :=
      add_pos_of_pos_of_nonneg hpos (curveHeight_lo _)
    have hm := ((hR.add curveHalf_ok).add (ha.add curveHalf_ok)).neg.div (hH.add hC) hden
    refine ⟨_,_,_,hC.sub curveHalf_ok,hm.mul hb,hm.mul hc,?_⟩
    rw [he] at eq ⊢
    linarith only [eq]
  · exact const_ok (hH.sub curveHalf_ok)

end Twelve.AF
end

/-! ## GlobalCornerBase -/
section
/- Exact integer tests decide whether all points lie inside a circle,
outside it, or beyond a horizontal or vertical tangent. Ambiguous tests
keep both affine enclosures. The two signed kernels use the same tests. -/
namespace Twelve.AF
open Real Ang

variable {X Y : AF} {p : Param} {x y : ℝ} {r : ℕ}

/- Integer lower bound for the absolute value, in fixed-point units. -/

lemma nearAbs_ok {A : IV} (h : A.Has x) : IV.rd (nearAbs A) ≤ |x| := by
  unfold nearAbs
  rcases le_total 0 (max A.lo (-A.hi)) with hl|hl
  · rw [max_eq_right hl]
    rcases le_total A.lo (-A.hi) with he|he
    · rw [max_eq_right he, IV.rd_neg]
      exact (neg_le_neg h.2).trans (neg_le_abs _)
    · rw [max_eq_left he]
      exact h.1.trans (le_abs_self _)
  · rw [max_eq_left hl, IV.rd_zero]
    exact abs_nonneg _

lemma nearAbs_nonneg (A : IV) : 0 ≤ IV.rd (nearAbs A) := by
  rw [← IV.rd_zero]
  exact IV.rd_mono (le_max_left _ _)

lemma farAbs_ok {A : IV} (h : A.Has x) : |x| ≤ IV.rd (spread A) := by
  simpa using spread_bound h (show |(1:ℝ)| ≤ 1 by norm_num)

lemma rd_pt (r : ℕ) : IV.rd r = pt r := by simp [IV.rd, pt, IV.D]

lemma inside_ok (hx : X.Has p x) (hy : Y.Has p y)
    (h : spread X.range ^ 2 + spread Y.range ^ 2 ≤ (r:ℤ) ^ 2) :
    x ^ 2 + y ^ 2 ≤ pt r ^ 2 := by
  have h' : IV.rd (spread X.range) ^ 2 + IV.rd (spread Y.range) ^ 2 ≤ IV.rd r ^ 2 := by
    have g : ((spread X.range : ℤ):ℝ) ^ 2 + ((spread Y.range : ℤ):ℝ) ^ 2 ≤
        ((r:ℤ):ℝ) ^ 2 := by exact_mod_cast h
    have hp := IV.Dreal
    unfold IV.rd
    field_simp
    linarith only [g]
  rw [rd_pt] at h'
  rw [← sq_abs x, ← sq_abs y]
  exact (add_le_add (pow_le_pow_left₀ (abs_nonneg _) (farAbs_ok hx.range) 2)
    (pow_le_pow_left₀ (abs_nonneg _) (farAbs_ok hy.range) 2)).trans h'

lemma outside_ok (hx : X.Has p x) (hy : Y.Has p y)
    (h : (r:ℤ) ^ 2 < nearAbs X.range ^ 2 + nearAbs Y.range ^ 2) :
    pt r ^ 2 < x ^ 2 + y ^ 2 := by
  have h' : IV.rd r ^ 2 < IV.rd (nearAbs X.range) ^ 2 + IV.rd (nearAbs Y.range) ^ 2 := by
    have g : ((r:ℤ):ℝ) ^ 2 <
        ((nearAbs X.range : ℤ):ℝ) ^ 2 + ((nearAbs Y.range : ℤ):ℝ) ^ 2 := by exact_mod_cast h
    have hp := IV.Dreal
    unfold IV.rd
    field_simp
    linarith only [g]
  rw [rd_pt] at h'
  rw [← sq_abs x, ← sq_abs y]
  exact h'.trans_le (add_le_add
    (pow_le_pow_left₀ (nearAbs_nonneg _) (nearAbs_ok hx.range) 2)
    (pow_le_pow_left₀ (nearAbs_nonneg _) (nearAbs_ok hy.range) 2))

/- Apply a first-quadrant formula to one coordinate of an odd function. -/

lemma Has.bySign (hx : X.Has p x) {f : AF → AF} {g : ℝ → ℝ}
    (hodd : g (-x) = -g x)
    (hf : ∀ {U : AF} {u : ℝ}, U.Has p u → 0 ≤ u → u ^ 2 = x ^ 2 → (f U).Has p (g u)) :
    (X.bySign f).Has p (g x) := by
  have pos (h : 0 ≤ x) := hf hx h rfl
  have neg (h : x ≤ 0) : (f X.neg).neg.Has p (g x) := by
    have t := (hf hx.neg (neg_nonneg.mpr h) (neg_sq _)).neg
    rwa [hodd, neg_neg] at t
  unfold AF.bySign
  split
  · next h => exact pos ((IV.rd_zero.symm.le.trans (IV.rd_mono h)).trans hx.range.1)
  split
  · next h => exact neg (hx.range.2.trans ((IV.rd_mono h).trans IV.rd_zero.le))
  rcases le_total 0 x with h|h
  · exact (pos h).left _
  · exact Has.right _ (neg h)

lemma Has.curved (hx : X.Has p x) (hy : Y.Has p y)
    {C : AF} {c : ℝ} {f : AF → AF} {g : ℝ → ℝ} {k : ℝ → ℝ → ℝ}
    (hc : C.Has p c)
    (hf : ∀ {U : AF} {u : ℝ}, U.Has p u → (f U).Has p (g u))
    (hout : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → pt r ^ 2 < a ^ 2 + b ^ 2 →
      signedK k a b = g a + g b - c)
    (h : pt r ^ 2 < x ^ 2 + y ^ 2) :
    (AF.curved X Y C f).Has p (signedK k x y) := by
  unfold AF.curved
  apply hx.bySign (g := fun a => signedK k a y) (Inner.signed_left_neg k x y)
  intro U u hu hpu hsu
  apply hy.bySign (g := fun b => signedK k u b) (Inner.signed_right_neg k u y)
  intro V v hv hpv hsv
  rw [hout u v hpu hpv (by rwa [hsu, hsv])]
  exact ((hf hu).add (hf hv)).sub hc

/- A tangent test is cheaper than evaluating two inverse trigonometric functions. -/

lemma Has.corner (hx : X.Has p x) (hy : Y.Has p y)
    {flat C : AF} {c : ℝ} {f : AF → AF} {g : ℝ → ℝ} {k : ℝ → ℝ → ℝ}
    (hc : C.Has p c)
    (hf : ∀ {U : AF} {u : ℝ}, U.Has p u → (f U).Has p (g u))
    (hflat : x ^ 2 + y ^ 2 ≤ pt r ^ 2 → flat.Has p (signedK k x y))
    (hout : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → pt r ^ 2 < a ^ 2 + b ^ 2 →
      signedK k a b = g a + g b - c)
    (hside : ∀ a b : ℝ, pt r ≤ a → signedK k a b = g b)
    (htop : ∀ a b : ℝ, pt r ≤ b → signedK k a b = g a) :
    (AF.corner X Y r flat C f).Has p (signedK k x y) := by
  have edge {U : AF} {u : ℝ} (hu : U.Has p u) (h : (r:ℤ) ≤ U.range.lo) :
      pt r ≤ u := by rw [← rd_pt]; exact (IV.rd_mono h).trans hu.range.1
  have back {U : AF} {u : ℝ} (hu : U.Has p u) (h : U.range.hi ≤ -(r:ℤ)) :
      pt r ≤ -u := by
    have hb := hu.range.2.trans (IV.rd_mono h)
    rw [IV.rd_neg, rd_pt] at hb
    linarith only [hb]
  have outer := hx.curved hy hc hf hout
  unfold AF.corner
  split
  · next h => rw [hside x y (edge hx h)]; exact hf hy
  split
  · next h => rw [htop x y (edge hy h)]; exact hf hx
  split
  · next h =>
      have ht := hside (-x) y (back hx h)
      rw [Inner.signed_left_neg] at ht
      have h' := (hf hy).neg
      rwa [← ht, neg_neg] at h'
  split
  · next h =>
      have ht := htop x (-y) (back hy h)
      rw [Inner.signed_right_neg] at ht
      have h' := (hf hx).neg
      rwa [← ht, neg_neg] at h'
  split
  · next h => exact hflat (inside_ok hx hy h)
  split
  · next h => exact outer (outside_ok hx hy h)
  rcases le_or_gt (x ^ 2 + y ^ 2) (pt r ^ 2) with h|h
  · exact (hflat h).left _
  · exact Has.right _ (outer h)

end Twelve.AF
end

/-! ## PrimSecant -/
section
/- A secant estimate for the circular segment primitive, valid even if
the interval crosses a point of tangency. -/
namespace Twelve
open Real Set
noncomputable section

namespace PrimSecant

variable {r b x y : ℝ}

lemma left_flat (hr : 0 < r) (hx : x ≤ -r) :
    primitive x r = (r^2 * (-(π/2))) / 2 := by
  have h : x / r ≤ -1 := (div_le_iff₀ hr).mpr (by linarith)
  rw [primitive, arcsin_of_le_neg_one h,
    Real.sqrt_eq_zero_of_nonpos (show r^2-x^2 ≤ 0 by nlinarith), mul_zero, add_zero]

lemma right_flat (hr : 0 < r) (hx : r ≤ x) :
    primitive x r = (r^2 * (π/2)) / 2 := by
  rw [primitive, arcsin_of_one_le ((one_le_div hr).mpr hx),
    Real.sqrt_eq_zero_of_nonpos (show r^2-x^2 ≤ 0 by nlinarith), mul_zero, add_zero]

lemma clipped_left (hr : 0 < r) (x : ℝ) :
    primitive x r = primitive (max x (-r)) r := by
  rcases le_total x (-r) with hx|hx
  · rw [max_eq_right hx, left_flat hr hx, left_flat hr le_rfl]
  · rw [max_eq_left hx]

lemma clipped_right (hr : 0 < r) (y : ℝ) :
    primitive y r = primitive (min y r) r := by
  rcases le_total y r with hy|hy
  · rw [min_eq_left hy]
  · rw [min_eq_right hy, right_flat hr hy, right_flat hr le_rfl]

/- Only interior derivatives are needed, even at the two tangencies. -/
lemma segment {l u : ℝ} (hr : 0 < r) (hl : -r ≤ l) (hu : u ≤ r) (h : l < u) :
    ∃ c ∈ Ioo l u, primitive u r - primitive l r = √(r^2-c^2) * (u-l) := by
  have hc : Continuous (fun z => primitive z r) := by
    unfold primitive
    fun_prop
  have hd (t : ℝ) (ht : t ∈ Ioo l u) :
      HasDerivAt (fun z => primitive z r) (√(r^2-t^2)) t := by
    have hb := mul_pos (sub_pos.mpr (ht.2.trans_le hu)) (sub_pos.mpr (hl.trans_lt ht.1))
    exact Inner.primitive_deriv hr (by linarith only [hb])
  obtain ⟨c,hc',he⟩ := exists_hasDerivAt_eq_slope (fun z => primitive z r)
    (fun t => √(r^2-t^2)) h hc.continuousOn hd
  exact ⟨c,hc',((eq_div_iff (sub_pos.mpr h).ne').mp he).symm⟩

lemma ordered_bounds (hr : 0 < r) (hb : 0 ≤ b) (hxy : x ≤ y)
    (hu : ∀ t, x ≤ t → t ≤ y → √(r^2-t^2) ≤ b) :
    0 ≤ primitive y r - primitive x r ∧ primitive y r - primitive x r ≤ b*(y-x) := by
  have hpos := mul_nonneg hb (sub_nonneg.mpr hxy)
  rcases le_or_gt y (-r) with hy|hy
  · rw [left_flat hr hy, left_flat hr (hxy.trans hy), sub_self]
    exact ⟨le_rfl,hpos⟩
  rcases le_or_gt r x with hx|hx
  · rw [right_flat hr (hx.trans hxy), right_flat hr hx, sub_self]
    exact ⟨le_rfl,hpos⟩
  let l := max x (-r)
  let u := min y r
  have hxl : x ≤ l := le_max_left _ _
  have huy : u ≤ y := min_le_left _ _
  have hlu : l ≤ u :=
    max_le (le_min hxy hx.le) (le_min hy.le (by linarith))
  have hx' : primitive x r = primitive l r := clipped_left hr x
  have hy' : primitive y r = primitive u r := clipped_right hr y
  rw [hx', hy']
  rcases hlu.eq_or_lt with e|hlt
  · rw [e, sub_self]
    exact ⟨le_rfl,hpos⟩
  obtain ⟨c,hc,he⟩ := segment hr (le_max_right _ _) (min_le_right _ _) hlt
  have hbound := hu c (hxl.trans hc.1.le) (hc.2.le.trans huy)
  rw [he]
  exact ⟨mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hlu),
    mul_le_mul hbound (sub_le_sub huy hxl) (sub_nonneg.mpr hlu) hb⟩

lemma ordered (hr : 0 < r) (hb : 0 ≤ b) (hxy : x ≤ y)
    (hu : ∀ t, x ≤ t → t ≤ y → √(r^2-t^2) ≤ b) :
    ∃ m, 0 ≤ m ∧ m ≤ b ∧ primitive y r - primitive x r = m*(y-x) := by
  rcases hxy.eq_or_lt with e|hlt
  · exact ⟨0,le_rfl,hb,by rw [e,sub_self,zero_mul]⟩
  have hp := sub_pos.mpr hlt
  obtain ⟨hn,hm⟩ := ordered_bounds hr hb hxy hu
  exact ⟨(primitive y r - primitive x r)/(y-x), div_nonneg hn hp.le,
    (div_le_iff₀ hp).mpr hm, (div_mul_cancel₀ _ hp.ne').symm⟩

end PrimSecant

/- A nonnegative secant slope bounded by any bound on the half-chord
length along the segment. Either endpoint order is allowed. -/
theorem prim_lipschitz {r b x y : ℝ} (hr : 0 < r) (hb : 0 ≤ b)
    (hu : ∀ t, min x y ≤ t → t ≤ max x y → Real.sqrt (r^2-t^2) ≤ b) :
    ∃ m, 0 ≤ m ∧ m ≤ b ∧ primitive y r - primitive x r = m*(y-x) := by
  rcases le_total x y with h|h
  · rw [min_eq_left h, max_eq_right h] at hu
    exact PrimSecant.ordered hr hb h hu
  · rw [min_eq_right h, max_eq_left h] at hu
    obtain ⟨m,hm,hm',e⟩ := PrimSecant.ordered hr hb h hu
    exact ⟨m,hm,hm',by linarith only [e]⟩

/- Both bounds can be transmitted to the secant, without first testing
whether the interval meets a tangent. A positive lower bound automatically
places both endpoints strictly inside the circle's horizontal span. -/
theorem prim_secant {r a b x y : ℝ} (hr : 0 < r)
    (hu : ∀ t, min x y ≤ t → t ≤ max x y →
      a ≤ Real.sqrt (r^2-t^2) ∧ Real.sqrt (r^2-t^2) ≤ b) :
    ∃ m, a ≤ m ∧ m ≤ b ∧ primitive y r - primitive x r = m*(y-x) := by
  have hx := hu x (min_le_left _ _) (le_max_left _ _)
  have hy := hu y (min_le_right _ _) (le_max_right _ _)
  have hb : 0 ≤ b := (Real.sqrt_nonneg _).trans hx.2
  rcases le_or_gt a 0 with ha|ha
  · obtain ⟨m,hm,hm',e⟩ := prim_lipschitz (x := x) (y := y) hr hb
      (fun t l u => (hu t l u).2)
    exact ⟨m,ha.trans hm,hm',e⟩
  have interior (z : ℝ) (hz : a ≤ √(r^2-z^2)) : -r < z ∧ z < r := by
    have hsq := Real.sqrt_pos.mp (ha.trans_le hz)
    exact abs_lt.mp (abs_lt_of_sq_lt_sq (sub_pos.mp hsq) hr.le)
  have ix := interior x hx.1
  have iy := interior y hy.1
  rcases lt_trichotomy x y with h|h|h
  · obtain ⟨c,hc,e⟩ := PrimSecant.segment hr ix.1.le iy.2.le h
    have h' := hu c ((min_le_left _ _).trans hc.1.le) (hc.2.le.trans (le_max_right _ _))
    exact ⟨_,h'.1,h'.2,e⟩
  · exact ⟨_,hx.1,hx.2,by rw [h]; ring⟩
  · obtain ⟨c,hc,e⟩ := PrimSecant.segment hr iy.1.le ix.2.le h
    have h' := hu c ((min_le_right _ _).trans hc.1.le) (hc.2.le.trans (le_max_left _ _))
    exact ⟨_,h'.1,h'.2,by linarith only [e]⟩

end
end Twelve
end

/-! ## TrigIV -/
section
namespace Twelve.IV
open Real Ang
variable {A B : IV} {x y : ℝ}

lemma rawTheta_sound (n r : ℕ) (hr : 0 < r) :
    (rawTheta n r).Has (arcsin ((n:ℝ)/r)/(π/2)) := by
  have p : (0:ℤ) < 2^46 := by norm_num
  have hd := Dreal
  have h (up : Bool) := estimate_correct (m:=base) (by norm_num [base]) hr 46 n up
  have hpi := pi_div_two_pos
  constructor
  · let z : ℤ := (estimate base 46 n r false:ℤ) * D
    have q := Int.ediv_mul_le z p.ne'
    have q' : ((z / 2^46:ℤ):ℝ) * 2^46 ≤ (estimate base 46 n r false:ℝ) * D := by
      unfold z at *
      exact_mod_cast q
    have g := h false
    simp only [Dir, Bool.false_eq_true,ite_false] at g
    change ((z / 2^46:ℤ):ℝ) / D ≤ _
    rw [div_le_div_iff₀ hd hpi]
    nlinarith only [mul_le_mul_of_nonneg_right q' hpi.le, mul_le_mul_of_nonneg_right g hd.le]
  · let z : ℤ := (estimate base 46 n r true:ℤ) * D
    have q := Int.lt_ediv_add_one_mul_self z p
    have q' : (estimate base 46 n r true:ℝ) * D ≤ (((z / 2^46:ℤ):ℝ)+1) * 2^46 := by
      unfold z at *
      exact_mod_cast q.le
    have g := h true
    simp only [Dir,ite_true] at g
    change _ ≤ ((z / 2^46+1:ℤ):ℝ) / D
    rw [div_le_div_iff₀ hpi hd,Int.cast_add,Int.cast_one]
    nlinarith only [mul_le_mul_of_nonneg_right q' hpi.le, mul_le_mul_of_nonneg_right g hd.le]

lemma angle1_sound (n : ℤ) {r : ℕ} (hr : 0 < r) :
    (angle1 n r).Has (arcsin (rd n / pt r)/(π/2)) := by
  rw [rd,pt,show (Ang.scale:ℝ) = D by simp [D],div_div_div_cancel_right₀ Dreal.ne']
  unfold angle1
  split
  · next hn =>
    have g := (rawTheta_sound (-n).toNat r hr).neg
    rw [show ((-n).toNat:ℝ) = -(n:ℝ) by exact_mod_cast Int.toNat_of_nonneg (neg_nonneg.mpr hn.le),
      neg_div,arcsin_neg,neg_div,neg_neg] at g
    exact g
  · next hn =>
    have g := rawTheta_sound n.toNat r hr
    rw [show (n.toNat:ℝ) = (n:ℝ) by exact_mod_cast Int.toNat_of_nonneg (le_of_not_gt hn)] at g
    exact g

lemma Has.angle (h : A.Has x) {r : ℕ} (hr : 0 < r) (hp : halfπ.Has (π/2)) :
    (A.angle r).Has (arcsin (x / pt r)) := by
  have g : (IV.mk (angle1 A.lo r).lo (angle1 A.hi r).hi).Has (arcsin (x / pt r) / (π/2)) := by
    exact ⟨(angle1_sound A.lo hr).1.trans
      (div_le_div_of_nonneg_right (arcsin_le_arcsin (div_le_div_of_nonneg_right h.1
        (pt_nonneg _))) pi_div_two_pos.le),
      (div_le_div_of_nonneg_right (arcsin_le_arcsin (div_le_div_of_nonneg_right h.2
        (pt_nonneg _))) pi_div_two_pos.le).trans (angle1_sound A.hi hr).2⟩
  simpa only [div_mul_cancel₀ _ pi_div_two_pos.ne'] using! g.mul hp
end Twelve.IV
end

/-! ## PiIV -/
section
namespace Twelve.IV
open Real

theorem halfπ_ok : halfπ.Has (π/2) := by
  norm_num [halfπ, Has, rd, D, Ang.scale]
  constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]

end Twelve.IV
end

/-! ## LinTrig -/
section
namespace Twelve.AF
open Real Ang
variable {p : Param} {X : AF} {x : ℝ} {r : ℕ}

lemma rad_ok (r : ℕ) : (IV.lit (r:ℤ)).Has (pt r) := by
  simpa only [IV.rd, IV.D, Int.cast_natCast, pt] using (IV.lit_ok (r:ℤ))

lemma radic_ok {A : IV} (hx : A.Has x) (r : ℕ) : (radic A r).Has (pt r ^ 2 - x ^ 2) :=
  (rad_ok r).sq.sub hx.sq

lemma valPrim_ok {A : IV} (hx : A.Has x) (hr : 0 < r) :
    (valPrim A r).Has (primitive x (pt r)) := by
  have h : (IV.lit 5000000000000000).Has (1/2) := by
    norm_num [IV.Has, IV.lit, IV.rd, IV.D, scale]
  unfold primitive
  rw [← mul_one_div]
  exact (((rad_ok r).sq.mul (hx.angle hr IV.halfπ_ok)).add
    (hx.mul (radic_ok hx r).fastSqrt)).mul h

lemma Has.asinA (h : X.Has p x) (hr : 0 < r) :
    (X.asinA r).Has p (arcsin (x / pt r)) := by
  unfold AF.asinA
  dsimp only
  split
  · next hv =>
    apply h.lift (f:=fun z => arcsin (z / pt r)) (d:=fun z => 1 / √(pt r ^ 2 - z ^ 2))
    · exact fun _ hz => hz.angle hr IV.halfπ_ok
    · intro z hz
      have he := radic_ok hz r
      exact ⟨Inner.asin_deriv (pt_pos hr) (sub_pos.mp (he.pos hv.1)),
        by simpa only [one_div] using he.fastSqrt.inv hv.2⟩
  · exact const_ok (h.range.angle hr IV.halfπ_ok)

lemma Has.primA (h : X.Has p x) (hr : 0 < r) :
    (X.primA r).Has p (primitive x (pt r)) := by
  have hx := h.range
  rcases h with ⟨a,b,c,ha,hb,hc,he⟩
  have ha' : X.range.Has a := by
    simpa using (range_aux (A:=X) ha hb hc (by norm_num : |(0:ℝ)| ≤ 1) (by norm_num : |(0:ℝ)| ≤ 1))
  let B := (radic X.range r).fastRoot
  have ht : ∀ t, min a x ≤ t → t ≤ max a x → B.Has √(pt r ^ 2 - t ^ 2) :=
    fun _ hlo hhi => (radic_ok (A:=X.range)
      ⟨(le_min ha'.1 hx.1).trans hlo, hhi.trans (max_le ha'.2 hx.2)⟩ r).fastSqrt
  obtain ⟨m,h1,h2,eq⟩ := prim_secant (pt_pos hr) (a:=IV.rd B.lo) (b:=IV.rd B.hi) ht
  have hm : B.Has m := ⟨h1,h2⟩
  exact ⟨_,_,_,valPrim_ok ha hr,hm.mul hb,hm.mul hc,by rw [he] at eq ⊢; linarith only [eq]⟩

end Twelve.AF
end

/-! ## GlobalCorner -/
section
/- Affine enclosures of the signed arc and signed disk primitives. -/
namespace Twelve.AF
open Real Ang

variable {X Y : AF} {p : Param} {x y : ℝ} {r : ℕ}

lemma quadrantArea_ok (r : ℕ) : (quadrantArea r).Has (pt r ^ 2 * π / 4) := by
  have hhalf : (IV.lit 5000000000000000).Has (1/2) := by
    norm_num [IV.lit, IV.Has, IV.rd, IV.D, scale]
  have hrad : (IV.lit r).Has (pt r) := by rw [← rd_pt]; exact IV.lit_ok _
  rw [show pt r ^ 2 * π / 4 = pt r ^ 2 * (π/2) * (1/2) by ring]
  exact (hrad.sq.mul IV.halfπ_ok).mul hhalf

lemma Has.arcK (hx : X.Has p x) (hy : Y.Has p y) (hr : 0 < r) :
    (AF.arcK X Y r).Has p (signedK (cap (pt r)) x y) := by
  have hp := pt_pos hr
  unfold AF.arcK
  refine hx.corner hy (g := fun z => arcsin (z / pt r)) (const_ok IV.halfπ_ok)
    (fun h => h.asinA hr) ?_ ?_ ?_ ?_
  · intro h
    rw [Inner.cap_inside hp h]
    exact const_ok IV.zero
  · intro a b ha hb h
    rw [signed_pos hp ha hb, cap, max_eq_left ((cap_switch ha hb hp).1 h.le),
      width_pos_arg hp ha, width_pos_arg hp hb]
  · exact fun _ b ha => Inner.cap_right hp ha b
  · exact fun a _ hb => Inner.cap_top hp hb a

lemma Has.areaK (hx : X.Has p x) (hy : Y.Has p y) (hr : 0 < r) :
    (AF.areaK X Y r).Has p (signedK (diskK (pt r)) x y) := by
  have hp := pt_pos hr
  unfold AF.areaK
  refine hx.corner hy (g := fun z => primitive z (pt r)) (const_ok (quadrantArea_ok r))
    (fun h => h.primA hr) ?_ ?_ ?_ ?_
  · intro h
    rw [Inner.disk_inside hp h]
    exact hx.mul hy
  · intro a b ha hb h
    rw [Inner.disk_signed_pos hp ha hb, diskK, ite_eq_left ⟨ha,hb⟩, ite_eq_right h.not_ge]
    ring
  · exact fun _ b ha => Inner.disk_right hp ha b
  · exact fun a _ hb => Inner.disk_top hp hb a

end Twelve.AF
end

/-! ## GlobalScore -/
section
/- Apply the two-dimensional finite difference to the corner enclosures,
then take exactly the weighted combination that defines the second charge. -/
namespace Twelve.AF
open Real Ang

variable {X Y : AF} {p : Param} {x y : ℝ}

lemma halfUnit_ok : halfUnit.Has p (1/2) := by
  apply const_ok
  norm_num [IV.Has, IV.lit, IV.rd, IV.D, scale]

lemma Has.fourAF (hx : X.Has p x) (hy : Y.Has p y)
    {K : AF → AF → AF} {k : ℝ → ℝ → ℝ}
    (hk : ∀ {U V : AF} {u v : ℝ}, U.Has p u → V.Has p v → (K U V).Has p (k u v)) :
    (AF.fourAF K X Y).Has p (diff4 k x y) := by
  have ha := hx.add halfUnit_ok
  have hb := hx.sub halfUnit_ok
  have hc := hy.add halfUnit_ok
  have hd := hy.sub halfUnit_ok
  exact (((hk ha hc).add (hk hb hd)).sub (hk hb hc)).sub (hk ha hd)

lemma centi_pt (n : ℕ) : pt (centi n) = (n:ℝ)/100 := by
  norm_num [pt, centi, scale]
  ring

lemma Has.arcSample (hx : X.Has p x) (hy : Y.Has p y) (n : ℕ) (hn : 0 < n) :
    (AF.arcSample X Y n).Has p (angular (xy x y) ((n:ℝ)/100)) := by
  have hp : 0 < centi n := Nat.mul_pos hn (by decide)
  rw [← centi_pt, angular_formula _ (pt_pos hp)]
  exact hx.fourAF hy (K := fun U V => AF.arcK U V (centi n))
    (k := signedK (cap (pt (centi n)))) (fun hu hv => hu.arcK hv hp)

lemma Has.diskSample (hx : X.Has p x) (hy : Y.Has p y) (n : ℕ) (hn : 0 < n) :
    (AF.diskSample X Y n).Has p (disk (xy x y) ((n:ℝ)/100)) := by
  have hp : 0 < centi n := Nat.mul_pos hn (by decide)
  rw [← centi_pt, disk_formula (pt_pos hp).le]
  exact hx.fourAF hy (K := fun U V => AF.areaK U V (centi n))
    (k := signedK (diskK (pt (centi n)))) (fun hu hv => hu.areaK hv hp)

lemma coeffB_ok (n : ℤ) : (coeffB n).Has ((n:ℝ)/10000000000) := by
  rw [show (n:ℝ)/10000000000 = IV.rd (n * 1000000) by
    norm_num [IV.rd, IV.D, scale]; ring]
  exact IV.lit_ok _

lemma weight57_ok : weight57.Has wt57 := by
  norm_num [weight57, IV.Has, IV.rd, IV.D, scale]
  constructor <;> linarith only [wt57_box.1, wt57_box.2]

lemma weight127_ok : weight127.Has wt127 := by
  norm_num [weight127, IV.Has, IV.rd, IV.D, scale]
  constructor <;> linarith only [wt127_box.1, wt127_box.2]

set_option maxHeartbeats 1400000 in
lemma Has.scoreAF (hx : X.Has p x) (hy : Y.Has p y) :
    (AF.scoreAF X Y).Has p (priceB.score (xy x y)) := by
  rw [Inner.score_eq]
  have h57 := Has.weight weight57_ok (hx.arcSample hy 57 (by decide))
  have h58 := Has.weight (coeffB_ok 361436280) (hx.arcSample hy 58 (by decide))
  have h70 := Has.weight (coeffB_ok 163219433) (hx.arcSample hy 70 (by decide))
  have h124 := Has.weight (coeffB_ok 1244173606) (hx.arcSample hy 124 (by decide))
  have h125 := Has.weight (coeffB_ok 66099880) (hx.arcSample hy 125 (by decide))
  have h127 := Has.weight weight127_ok (hx.arcSample hy 127 (by decide))
  have h128 := Has.weight (coeffB_ok 269370551) (hx.arcSample hy 128 (by decide))
  have h132 := Has.weight (coeffB_ok 349325112) (hx.arcSample hy 132 (by decide))
  have h18 := Has.weight (coeffB_ok 3738938098) (hx.diskSample hy 18 (by decide))
  have h95 := Has.weight (coeffB_ok 76935855) (hx.diskSample hy 95 (by decide))
  have h97 := Has.weight (coeffB_ok 191269751) (hx.diskSample hy 97 (by decide))
  have h98 := Has.weight (coeffB_ok (-239953142)) (hx.diskSample hy 98 (by decide))
  have h99 := Has.weight (coeffB_ok 32624977) (hx.diskSample hy 99 (by decide))
  have h105 := Has.weight (coeffB_ok (-265679889)) (hx.diskSample hy 105 (by decide))
  have h110 := Has.weight (coeffB_ok 300520443) (hx.diskSample hy 110 (by decide))
  have h112 := Has.weight (coeffB_ok (-144343689)) (hx.diskSample hy 112 (by decide))
  have h113 := Has.weight (coeffB_ok (-8279523065)) (hx.diskSample hy 113 (by decide))
  have h114 := Has.weight (coeffB_ok 13368422375) (hx.diskSample hy 114 (by decide))
  simpa only [Int.cast_ofNat, Int.cast_neg, Nat.cast_ofNat] using!
    ((((h57.add h58).add (h70.add h124)).add ((h125.add h127).add (h128.add (h132.add h18)))).add (((h95.add h97).add (h98.add h99)).add ((h105.add h110).add (h112.add (h113.add h114)))))

end Twelve.AF
end

/-! ## ScoreLimit -/
section
namespace Twelve.AF
open Ang

def p0 : Param := ⟨0,0,by norm_num,by norm_num⟩
lemma centerT_ok : centerT.Has p0 (3/2) := by
  apply const_ok
  norm_num [IV.Has, IV.lit, IV.rd, IV.D, scale]

set_option maxRecDepth 32768
set_option maxHeartbeats 15000000

private theorem checkP : (scoreAF halfUnit halfUnit).range.hi ≤ targetP := by decide +kernel
private theorem checkT : (scoreAF centerT halfUnit).range.hi ≤ targetT := by decide +kernel

lemma priceP_le : priceB.score P ≤ IV.rd targetP :=
  (Has.scoreAF (halfUnit_ok (p:=p0)) halfUnit_ok).range.2.trans (IV.rd_mono checkP)

lemma priceT_le : priceB.score T ≤ IV.rd targetT :=
  (Has.scoreAF centerT_ok halfUnit_ok).range.2.trans (IV.rd_mono checkT)

variable {p : Param} {X Y : AF} {x y : ℝ}

lemma Has.aboveP (hx : X.Has p x) (hy : Y.Has p y) (ok : AF.aboveP X Y = true) :
    priceB.score P < priceB.score (xy x y) :=
  priceP_le.trans_lt ((IV.rd_lt (of_decide_eq_true ok)).trans_le (hx.scoreAF hy).range.1)

lemma Has.aboveT (hx : X.Has p x) (hy : Y.Has p y) (ok : AF.aboveT X Y = true) :
    priceB.score T < priceB.score (xy x y) :=
  priceT_le.trans_lt ((IV.rd_lt (of_decide_eq_true ok)).trans_le (hx.scoreAF hy).range.1)
end Twelve.AF
end

/-! ## CheckCore -/
section
namespace Twelve.Ang
open AF

lemma outsideOne {x y : ℝ} {l v : ℕ} (hl : pt l ≤ x) (hv : pt v ≤ y)
    (h : scale*scale < l*l+v*v) : 1 < x^2+y^2 := by
  have hs : (0:ℝ) < scale := by norm_num [scale]
  have e : (scale:ℝ)*scale < (l:ℝ)*l+(v:ℝ)*v := by exact_mod_cast h
  apply lt_of_lt_of_le _ (add_le_add
    (pow_le_pow_left₀ (pt_nonneg _) hl 2) (pow_le_pow_left₀ (pt_nonneg _) hv 2))
  unfold pt
  field_simp
  linarith only [e]

lemma central_close {x : ℝ} {l u : ℕ} (hl : pt l ≤ x) (hu : x ≤ pt u)
    (a : 495*10^13 ≤ l) (b : u ≤ 505*10^13) : |x-1/2| ≤ 1/200 := by
  have h1 := (pt_mono a).trans hl
  have h2 := hu.trans (pt_mono b)
  norm_num [pt,scale] at h1 h2
  rw [abs_le]
  constructor <;> linarith only [h1,h2]

theorem nodeC_sound (B : Box) (ok : nodeC B = true) : Covers CoreTest B := by
  intro x y _ hm
  rcases hm with ⟨hl,hu,hv,hw⟩
  obtain ⟨p,hx,hy⟩ := box_ok ⟨hl,hu⟩ ⟨hv,hw⟩
  unfold nodeC at ok
  split at ok
  · next h =>
    have hxy := innerLocal x y (central_close hl hu h.1 h.2.1)
      (central_close hv hw h.2.2.1 h.2.2.2)
    exact ⟨fun _ => hxy,fun _ _ => gap.trans_le hxy.1⟩
  split at ok
  · next he =>
    refine ⟨fun h => False.elim ((outsideOne hl hv he).not_ge h),fun _ h => ?_⟩
    split at ok
    · next hx' =>
      have e := (pt_mono hx').trans hl
      norm_num [pt,unit,scale] at e
      linarith only [e,h]
    · exact hx.aboveT hy ok
  · have h := hx.aboveP hy ok
    exact ⟨fun _ => ⟨h.le,fun eq => (h.ne' eq).elim⟩,fun _ _ => gap.trans h⟩

theorem core_of_cover (h : Covers CoreTest root) : ∀ x y, zone x y → CoreTest x y :=
  fun x y hz => h x y hz (root_mem hz)
end Twelve.Ang

namespace Twelve.Ang

theorem checked_sound {p : ℝ → ℝ → Prop} {f : Box → Bool}
    (test : ∀ B, f B = true → Covers p B) {B : Box} (ht : Checked f B) : Covers p B := by
  induction ht with
  | leaf h =>
      rw [Bool.or_eq_true] at h
      exact h.elim (fun e _ _ hz hm => (outside_sound hz hm e).elim) (test _)
  | branch _ _ hl hr => exact glue hl hr
  | cutX m _ _ hl hr =>
    intro x y hz hm
    rcases le_total x (pt m) with h|h
    · exact hl x y hz ⟨hm.1,h,hm.2.2⟩
    · exact hr x y hz ⟨h,hm.2.1,hm.2.2⟩
  | cutY m _ _ hl hr =>
    intro x y hz hm
    rcases le_total y (pt m) with h|h
    · exact hl x y hz ⟨hm.1,hm.2.1,hm.2.2.1,h⟩
    · exact hr x y hz ⟨hm.1,hm.2.1,h,hm.2.2.2⟩

end Twelve.Ang
end

/-! ## CheckEdge -/
section
/- Check the outer boundary one height interval at a time. The interval
around T uses the strict local minimum. Everywhere else we can certify
strict inequality by evaluating the affine enclosure on the circle. -/

namespace Twelve.Ang

def CoversE (v w : ℕ) : Prop :=
  ∀ y : ℝ, pt v ≤ y → y ≤ pt w → EdgeTest y

theorem nodeE_sound {v w : ℕ} (ok : nodeE v w = true) : CoversE v w := by
  intro y hl hu x hx hb
  rcases Bool.or_eq_true_iff.mp ok with h | h
  · obtain ⟨hv, hw⟩ := of_decide_eq_true h
    have h₁ := (pt_mono hv).trans hl
    have h₂ := hu.trans (pt_mono hw)
    norm_num [pt, scale] at h₁ h₂
    apply outerLocal x y hb hx
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · obtain ⟨p,_,hY⟩ := AF.box_ok (l := 0) (h := 0) (x := 0)
      (v := v) (w := w) (y := y) (by simp [pt_zero]) ⟨hl,hu⟩
    have hX := hY.curve
    have he : Real.sqrt (5-(y+1/2)^2) - 1/2 = x := by
      rw [show 5-(y+1/2)^2 = (x+1/2)^2 by linarith only [hb],
        Real.sqrt_sq (by linarith), add_sub_cancel_right]
    rw [he] at hX
    have hlt := hX.aboveT hY h
    exact ⟨hlt.le,fun heq => (hlt.ne' heq).elim⟩

theorem glueE {v w : ℕ} (h1 : CoversE v ((v+w)/2)) (h2 : CoversE ((v+w)/2) w) :
    CoversE v w := by
  intro y hl hu
  rcases le_total y (pt ((v+w)/2)) with h | h
  · exact h1 y hl h
  · exact h2 y h hu

theorem edge_of_cover (h : CoversE 0 (109*unit)) :
    ∀ y, 0 ≤ y → y ≤ 109/100 → EdgeTest y := by
  intro y hy hu
  exact h y (by rwa [pt_zero])
    (by rwa [show pt (109*unit) = 109/100 by norm_num [pt, unit, scale]])

end Twelve.Ang

namespace Twelve.Ang

theorem checkedE_sound {v w : ℕ} (ht : CheckedE v w) : CoversE v w := by
  induction ht with
  | leaf h => exact nodeE_sound h
  | branch _ _ hl hr => exact glueE hl hr
  | cut m _ _ hl hr =>
    intro y hlo hhi
    rcases le_total y (pt m) with h|h
    · exact hl y hlo h
    · exact hr y h hhi

end Twelve.Ang
end
end

-- World.lean
section
/-! World-coordinate statements for twelve freely translated and rotated
unit squares in a closed Euclidean disk. The disk center is arbitrary, and
the radius here is the actual radius. -/
namespace Twelve
noncomputable section
open Rigid

/-- Membership in the closed unit square of center c and angle θ. -/
def worldClosed (c : Point) (θ : ℝ) (p : Point) : Prop :=
  |(frame θ (p-c)).1| ≤ 1/2 ∧ |(frame θ (p-c)).2| ≤ 1/2

/-- Membership in its interior. -/
def worldInside (c : Point) (θ : ℝ) (p : Point) : Prop :=
  |(frame θ (p-c)).1| < 1/2 ∧ |(frame θ (p-c)).2| < 1/2

/-- Every closed square is contained in the disk about d, and no two
interiors intersect. The centers and angles are arbitrary functions of i. -/
def WorldPacking (d : Point) (c : Fin 12 → Point) (θ : Fin 12 → ℝ) (R : ℝ) : Prop :=
  0 ≤ R ∧
  (∀ i z, worldClosed (c i) (θ i) z → norm2 (z-d) ≤ R^2) ∧
  ∀ i j, i ≠ j → ∀ z, worldInside (c i) (θ i) z → ¬ worldInside (c j) (θ j) z

/-- Encode a world square by its center in a frame parallel to its sides,
with origin at the disk center. -/
def relativeSquare (d c : Point) (θ : ℝ) : Square :=
  ⟨(frame θ (c-d)).1, (frame θ (c-d)).2, θ⟩

lemma world_frame (d c : Point) (θ : ℝ) (z : Point) :
    frame θ (z-c) = frame θ (z-d) - frame θ (c-d) := by
  rw [← frame_sub]
  congr 1
  apply Prod.ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring

lemma worldClosed_relative (d c : Point) (θ : ℝ) (z : Point) :
    worldClosed c θ z ↔ (relativeSquare d c θ).closed (z-d) := by
  rw [worldClosed, world_frame d]
  rfl

lemma worldInside_relative (d c : Point) (θ : ℝ) (z : Point) :
    worldInside c θ z ↔ (relativeSquare d c θ).inside (z-d) := by
  rw [worldInside, world_frame d]
  rfl

lemma relative_center_inverse (d : Point) (q : Square) :
    relativeSquare d (center q + d) q.θ = q := by
  rw [relativeSquare, add_sub_cancel_right, local_center]

theorem world_packing_iff {d : Point} {c : Fin 12 → Point} {θ : Fin 12 → ℝ} {R : ℝ} :
    WorldPacking d c θ R ↔ 0 ≤ R ∧ Packing (fun i => relativeSquare d (c i) (θ i)) (R^2) := by
  constructor
  · intro p
    refine ⟨p.1, ?_, ?_⟩
    · intro i z hz
      have h := p.2.1 i (z+d)
      rw [worldClosed_relative d, add_sub_cancel_right] at h
      exact h hz
    · intro i j hij z hi hj
      have h := p.2.2 i j hij (z+d)
      rw [worldInside_relative d, worldInside_relative d, add_sub_cancel_right] at h
      exact h hi hj
  · rintro ⟨hR,p⟩
    refine ⟨hR, ?_, ?_⟩
    · intro i z hz
      exact p.1 i _ ((worldClosed_relative d _ _ _).mp hz)
    · intro i j hij z hi hj
      exact p.2 i j hij _ ((worldInside_relative d _ _ _).mp hi)
        ((worldInside_relative d _ _ _).mp hj)

/-- The two parameterizations describe exactly the same feasible radii. -/
theorem world_feasible_iff (d : Point) (R : ℝ) :
    (∃ c θ, WorldPacking d c θ R) ↔ 0 ≤ R ∧ feasible (R^2) := by
  constructor
  · rintro ⟨c,θ,p⟩
    obtain ⟨hR,h⟩ := world_packing_iff.mp p
    exact ⟨hR,_,h⟩
  · rintro ⟨hR,Q,p⟩
    refine ⟨fun i => center (Q i) + d, fun i => (Q i).θ, world_packing_iff.mpr ⟨hR,?_⟩⟩
    simpa only [relative_center_inverse] using p

theorem world_upper (d : Point) : ∃ c θ, WorldPacking d c θ (Real.sqrt 5) := by
  refine (world_feasible_iff d _).mpr ⟨Real.sqrt_nonneg _,?_⟩
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  exact feasible_five

/-- The least radius of a disk with any prescribed center. -/
theorem world_least (B : Bounds) (d : Point) :
    IsLeast {R : ℝ | ∃ c θ, WorldPacking d c θ R} (Real.sqrt 5) := by
  refine ⟨world_upper d, ?_⟩
  intro R h
  obtain ⟨hR,hf⟩ := (world_feasible_iff d R).mp h
  exact Real.sqrt_le_iff.mpr ⟨hR,(optimum_of_bounds B).2 hf⟩

/-- After translation of the disk center to the origin, one rotation and
one relabeling identify every optimal square with its cell of the cross. -/
theorem world_unique (B : Bounds) {d : Point} {c : Fin 12 → Point} {θ : Fin 12 → ℝ}
    (p : WorldPacking d c θ (Real.sqrt 5)) :
    ∃ t : ℝ, ∃ σ : Equiv.Perm (Fin 12), ∀ i z,
      (worldClosed (c i) (θ i) z ↔ (cross (σ i)).closed (frame t (z-d))) ∧
      (worldInside (c i) (θ i) z ↔ (cross (σ i)).inside (frame t (z-d))) := by
  obtain ⟨_,h⟩ := world_packing_iff.mp p
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)] at h
  obtain ⟨t,σ,e⟩ := rigidity_both h (classified B h)
  exact ⟨t,σ,fun i z => ⟨(worldClosed_relative d _ _ _).trans (e i (z-d)).1,
    (worldInside_relative d _ _ _).trans (e i (z-d)).2⟩⟩

end
end Twelve
end

-- Capacity.lean
section
/-! The disk of squared radius five has capacity exactly twelve. -/
namespace Twelve
open Finset

private lemma restrict_packing {m n : ℕ} {Q : Fin n → Square}
    (p : Packing Q 5) (f : Fin m → Fin n) (hf : Function.Injective f) :
    Packing (fun i => Q (f i)) 5 :=
  ⟨fun i => p.1 (f i), fun i j hij => p.2 (f i) (f j) (hf.ne hij)⟩

/-- Deleting any square would leave exactly four inner squares. Comparing
two deletions makes every flag equal, which is incompatible with that count. -/
private theorem no_thirteen (B : Bounds) {Q : Fin 13 → Square} (p : Packing Q 5) : False := by
  have drop_one (i : Fin 13) :
      ∑ j, flag (Q j) = flag (Q i) + 4 := by
    let R : Fin 12 → Square := fun j => Q (i.succAbove j)
    have hR : Packing R 5 := restrict_packing p i.succAbove Fin.succAbove_right_injective
    have h4 : nInner R = 4 := (classified B hR).1
    calc
      _ = flag (Q i) + ∑ j, flag (R j) :=
        Fin.sum_univ_succAbove (n := 12) (fun j => flag (Q j)) i
      _ = _ := by simp [sum_flag R, h4]
  have same (i : Fin 13) : flag (Q i) = flag (Q 0) :=
    add_right_cancel ((drop_one i).symm.trans (drop_one 0))
  have total : ∑ j, flag (Q j) = 13 * flag (Q 0) := by
    calc
      _ = ∑ _j : Fin 13, flag (Q 0) := Finset.sum_congr rfl (fun i _ => same i)
      _ = _ := by simp
  have e := total.symm.trans (drop_one 0)
  unfold flag at e
  split at e <;> norm_num at e

/-- Exactly twelve unit squares can be packed in the closed disk of radius √5. -/
theorem capacity (B : Bounds) :
    IsGreatest {n : ℕ | ∃ Q : Fin n → Square, Packing Q 5} 12 := by
  refine ⟨⟨cross,upper⟩, ?_⟩
  rintro n ⟨Q,p⟩
  by_contra h
  have hn : 13 ≤ n := Nat.succ_le_of_lt (lt_of_not_ge h)
  exact no_thirteen B (restrict_packing p (Fin.castLE hn) (Fin.castLE_injective hn))

end Twelve
end

