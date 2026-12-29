module

public import DiskTwelveCore
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section

/-!
# Checking sampled trigonometric functions with integer arithmetic

Let the first quadrant have n equal subdivisions. This checker uses
a single degree-14 Taylor polynomial on the half-angle and the cosine
double-angle formula. Its output is valid at scales up to 10^12. A
table generator may use any algorithm to propose the samples.
-/
namespace Twelve.DiskTrig
open Real

/-- Rational half-angle. The error in the numerator's approximation of
π times 10^20 is less than 1. -/
def T (k : ℕ) : ℕ := k * 314159265358979323846
def D (n : ℕ) : ℕ := 4*n*10^20
def Q (d : ℕ) : ℕ := 87178291200*d^14
def P (t d : ℕ) : ℕ :=
  Q d + 3632428800*t^4*d^10 + 2162160*t^8*d^6 + 182*t^12*d^2
def N (t d : ℕ) : ℕ :=
  43589145600*t^2*d^12 + 121080960*t^6*d^8 + 24024*t^10*d^4 + t^14

/-- Check agreement to within one unit with the rational approximation.
Use only natural-number arithmetic, including in the differences. -/
def check (n a k c : ℕ) : Bool :=
  let t := T k
  let d := D n
  let q := Q d
  let p := P t d
  let m := N t d
  let l := 2*a*(p-m)^2
  let g := (a+c)*q^2
  decide (m ≤ p) && decide (l ≤ g + q^2) && decide (g ≤ l + q^2)

noncomputable section

def poly (x : ℝ) : ℝ :=
  1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 +
  x^12/479001600 - x^14/87178291200

theorem poly_eq (t d : ℕ) (hd : 0 < d) :
    poly ((t:ℝ)/d) = ((P t d : ℝ) - (N t d : ℝ)) / (Q d : ℝ) := by
  unfold poly P N Q
  push_cast
  field_simp
  ring

theorem poly_error (x : ℝ) (hx : |x| ≤ 1) :
    |cos x - poly x| ≤ 1 / 20922789888000 := by
  have h := abs_cos_sub_sum_range_le hx 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  convert h.trans (div_le_div_of_nonneg_right
    (show |x|^16 ≤ 1 by simpa using pow_le_pow_left₀ (abs_nonneg _) hx 16)
    (by norm_num : (0:ℝ) ≤ 20922789888000)) using 2
  unfold poly
  ring

theorem half_approx (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) :
    |cos ((k:ℝ)*(π/(2*n))/2) - poly ((T k : ℝ) / D n)| ≤ 1/10^13 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
  have h1 : |(T k : ℝ) / D n| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    unfold T D
    push_cast
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h2 : |(k:ℝ)*(π/(2*n))/2 - (T k : ℝ) / D n| ≤ 1/10^20 := by
    rw [abs_le]
    unfold T D
    push_cast
    constructor <;> field_simp <;>
      linarith only [hk', Nat.cast_nonneg (α := ℝ) k,
        mul_le_mul_of_nonneg_left pi_gt_d20.le (Nat.cast_nonneg (α := ℝ) k),
        mul_le_mul_of_nonneg_left pi_lt_d20.le (Nat.cast_nonneg (α := ℝ) k)]
  refine (abs_sub_le _ (cos ((T k : ℝ) / D n)) _).trans ?_
  linarith only [poly_error _ h1,(abs_cos_sub_cos_le _ _).trans h2]

theorem twice_error (x p : ℝ) (hp : |cos (x/2) - p| ≤ 1/10^13) :
    |cos x - (2*p^2-1)| ≤ 1/10^12 := by
  have h : |cos (x/2) + p| ≤ 3 := by
    have ht := abs_le.mp hp
    rw [abs_le]
    constructor <;> linarith [ht.1,ht.2,neg_one_le_cos (x/2),cos_le_one (x/2)]
  have he : cos x = 2 * cos (x/2)^2 - 1 := by
    simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using cos_two_mul (x/2)
  rw [he,show 2*cos (x/2)^2 - 1 - (2*p^2-1) = 2 * ((cos (x/2) - p)*(cos (x/2) + p)) by ring,
      abs_mul,abs_two,abs_mul]
  linarith only [mul_le_mul hp h (abs_nonneg _) (by norm_num)]

theorem arith (a c p m q : ℕ) (hq : 0 < q) (hp : m ≤ p)
    (hl : 2*a*(p-m)^2 ≤ (a+c)*q^2 + q^2)
    (hu : (a+c)*q^2 ≤ 2*a*(p-m)^2 + q^2) :
    |(a:ℝ) * (2 * (((p:ℝ) - m) / q)^2 - 1) - c| ≤ 1 := by
  have hl' : 2*(a:ℝ)*((p:ℝ)-m)^2 ≤ ((a:ℝ)+c)*q^2 + (q:ℝ)^2 := by
    exact_mod_cast hl
  have hu' : ((a:ℝ)+c)*q^2 ≤ 2*(a:ℝ)*((p:ℝ)-m)^2 + (q:ℝ)^2 := by
    exact_mod_cast hu
  rw [abs_le]
  constructor <;> field_simp <;> linarith

theorem check_sound (n a k c : ℕ) (hn : 0 < n) (ha : a ≤ 10^12) (hk : k ≤ n)
    (hc : check n a k c = true) :
    |(a:ℝ) * cos ((k:ℝ)*(π/(2*n))) - c| ≤ 2 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hd : 0 < D n := by unfold D; positivity
  have hq : 0 < Q (D n) := by unfold Q; positivity
  have hp := arith _ _ _ _ _ hq hc.1.1 hc.1.2 hc.2
  rw [← poly_eq _ _ hd] at hp
  have he := twice_error _ _ (half_approx _ _ hn hk)
  have ha' : (a:ℝ) ≤ 10^12 := by exact_mod_cast ha
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ hp |>.trans (by norm_num : (1:ℝ)+1 ≤ 2))
  rw [←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg a)]
  exact (mul_le_mul ha' he (abs_nonneg _) (by norm_num)).trans (by norm_num)

end
end Twelve.DiskTrig
