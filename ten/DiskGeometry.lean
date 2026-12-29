module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

public import Batteries.Data.Nat.Basic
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

theorem shrink_coordinate (x a t : ℝ) (h : |x-a| ≤ 1/2) (ht : 0 < t) (ht' : t < 1) :
    |a + (1-t)*(x-a) - a| < 1/2 := by
  rw [add_sub_cancel_left, abs_mul, abs_of_pos (sub_pos.mpr ht')]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (by linarith)) (by linarith)

end
end Twelve.Rigid
end
