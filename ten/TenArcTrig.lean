module

public import DiskGeometry
public import Geometry

@[expose] public section

/-!
# Chord inequalities at the test circle for ten squares

The horizontal projection of a chord between two ordered points in
the right semicircle is controlled by their angular spacing. Comparing
cosines of a sum instead handles endpoints on perpendicular edges.
-/
namespace Twelve.TenArc
open Real Ten
noncomputable section

def r : ℝ := √(1+1/√2)
def S (t : ℝ) : ℝ := arcsin (t/r)
def C (t : ℝ) : ℝ := r * cos (S t)

theorem r_sq : r^2 = 1+u := by
  unfold r u
  rw [Real.sq_sqrt (by positivity)]
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  field_simp
  nlinarith

theorem u_pos : 0 < u := by linarith [u_bounds.2.1]
theorem r_pos : 0 < r := by unfold r; positivity

theorem u_approx : 70710/100000 < u ∧ u < 70711/100000 := by
  constructor <;> nlinarith [u_bounds.1,u_pos]

theorem r_approx : 13/10 < r ∧ r < 130657/100000 := by
  constructor <;> nlinarith [r_sq,r_pos,u_approx.1,u_approx.2]

theorem ur : u*r^2 = u+1/2 := by rw [r_sq]; nlinarith [u_bounds.1]

theorem S_mono : Monotone S :=
  fun _ _ h => arcsin_le_arcsin (div_le_div_of_nonneg_right h r_pos.le)

theorem S_neg (t : ℝ) : S (-t) = - S t := by rw [S, neg_div, arcsin_neg]; rfl
theorem S_nonneg {t : ℝ} (h : 0 ≤ t) : 0 ≤ S t :=
  arcsin_nonneg.mpr (div_nonneg h r_pos.le)
theorem S_nonpos {t : ℝ} (h : t ≤ 0) : S t ≤ 0 :=
  arcsin_nonpos.mpr (div_nonpos_of_nonpos_of_nonneg h r_pos.le)
theorem S_max (t : ℝ) : S t ≤ π/2 := arcsin_le_pi_div_two _
theorem S_saturated {t : ℝ} (h : r ≤ t) : S t = π/2 :=
  arcsin_of_one_le ((one_le_div r_pos).mpr h)
theorem C_nonneg (t : ℝ) : 0 ≤ C t := mul_nonneg r_pos.le (cos_arcsin_nonneg _)
theorem sin_S {t : ℝ} (hl : -r ≤ t) (hu : t ≤ r) : r * sin (S t) = t := by
  have h1 : -1 ≤ t/r := by rw [le_div_iff₀ r_pos]; linarith
  have h2 := (div_le_one r_pos).mpr hu
  rw [S, sin_arcsin h1 h2, mul_div_cancel₀ _ r_pos.ne']

theorem C_sq {t : ℝ} (hl : -r ≤ t) (hu : t ≤ r) : C t ^ 2 = r^2 - t^2 := by
  unfold C
  have h := congrArg (fun z : ℝ => z^2) (sin_S hl hu)
  linear_combination r^2 * Real.sin_sq_add_cos_sq (S t) - h

theorem cos_sum {a b : ℝ} (hal : -r ≤ a) (har : a ≤ r) (hbl : -r ≤ b) (hbr : b ≤ r) :
    r^2 * cos (S a + S b) = C a * C b - a * b := by
  rw [cos_add]
  unfold C
  linear_combination - (r * sin (S b)) * sin_S hal har - a * sin_S hbl hbr

theorem cos_diff {a b : ℝ} (hal : -r ≤ a) (har : a ≤ r) (hbl : -r ≤ b) (hbr : b ≤ r) :
    r^2 * cos (S a - S b) = C a * C b + a * b := by
  rw [cos_sub]
  unfold C
  linear_combination (r * sin (S b)) * sin_S hal har + a * sin_S hbl hbr

theorem perp_identity {a b : ℝ} (hal : -r ≤ a) (har : a ≤ r)
    (hbl : -r ≤ b) (hbr : b ≤ r) (t : ℝ) (ht : t^2 = 1/2) :
    (C a * C b)^2 - (t*r^2 + a*b)^2 =
    r^2 * ((1+u)/2 - (a^2 + b^2 + 2*t*a*b)) := by
  rw [mul_pow (C a), C_sq hal har, C_sq hbl hbr]
  linear_combination -r^4 * ht + (r^2/2) * r_sq

theorem S_one_half_lt : S (1/2) < π/4 := by
  unfold S
  rw [arcsin_lt_iff_lt_sin' ⟨by linarith [pi_pos],by linarith [pi_pos]⟩,sin_pi_div_four,
    div_lt_iff₀ r_pos]
  change 1/2 < u * r
  nlinarith [u_bounds.2.1,r_approx.1]

/-- A chord with vertical projection one has angle at least π/4.
If equality holds, the endpoint heights are ±1/2. -/
theorem opposite (a b : ℝ) (h : a - b = 1) (ha : a ≤ r) (hb : -r ≤ b) :
    π/4 ≤ S a - S b ∧ (S a - S b = π/4 → a = 1/2 ∧ b = -1/2) := by
  have hc := cos_diff (show -r ≤ a by linarith) ha hb (show b ≤ r by linarith)
  have hca := C_sq (show -r ≤ a by linarith) ha
  have hcb := C_sq hb (show b ≤ r by linarith)
  have hch : (C a - C b)^2 = 2*r^2*(u - cos (S a - S b)) := by
    linear_combination hca + hcb + 2 * hc - (a-b+1) * h - 2 * ur + 2 * r_sq
  have hπ : cos (π/4) = u := cos_pi_div_four
  constructor
  · by_contra! hh
    have hlt := cos_lt_cos_of_nonneg_of_le_pi
      (sub_nonneg.mpr (S_mono (by linarith : b ≤ a))) (by linarith [pi_pos]) hh
    have hneg := mul_neg_of_pos_of_neg (show 0 < 2*r^2 by have := r_pos; positivity)
      (show u - cos (S a - S b) < 0 by linarith)
    linarith [sq_nonneg (C a - C b)]
  · intro heq
    rw [heq,hπ,sub_self,mul_zero] at hch
    have he : C a = C b := sub_eq_zero.mp (sq_eq_zero_iff.mp hch)
    rw [he] at hca
    constructor <;> nlinarith [congrArg (fun z => z * (a+b)) h]

theorem cos_3pi : cos (3*π/4) = -u := by
  rw [show 3*π/4 = π - π/4 by ring,cos_pi_sub,cos_pi_div_four]
  rfl

end
end Twelve.TenArc
