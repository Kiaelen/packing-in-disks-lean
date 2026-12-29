module

public import Construction

@[expose] public section

/-! Algebraic pieces of the arc comparison and the tilted-square argument.
These theorems do not assume correctness of an external executable.
They are not the complete packing lower bound. -/
namespace Ten
open Real
noncomputable section

def u : ℝ := √2 / 2

theorem u_bounds : u^2 = 1/2 ∧ 2/3 < u ∧ u < 1 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have g := Real.sqrt_nonneg (2:ℝ)
  unfold u
  refine ⟨?_,?_,?_⟩ <;> nlinarith

/-- Squared near-edge inequality, including its sharp equality case. -/
theorem near_edges (A B : ℝ) (hs : 0 ≤ A+B)
    (hw : (A+1)^2 + (B+1)^2 ≤ 9/2) :
    A^2+B^2+2*u*A*B ≤ (1+u)/2 ∧
    (A^2+B^2+2*u*A*B = (1+u)/2 → A=1/2 ∧ B=1/2) := by
  have ht : A+B ≤ 1 := by
    by_contra! h
    nlinarith [sq_nonneg (A-B)]
  have h1 : 0 < 1-u := by linarith [u_bounds.2.2]
  have h2 : 0 < 3*u-2 := by linarith [u_bounds.2.1]
  have h3 : 0 ≤ u := by linarith [u_bounds.2.1]
  have p : 0 ≤ (1-u)*(9/2-((A+1)^2+(B+1)^2)) :=
    mul_nonneg h1.le (sub_nonneg.mpr hw)
  have q : 0 ≤ u*(A+B)*(1-(A+B)) :=
    mul_nonneg (mul_nonneg h3 hs) (sub_nonneg.mpr ht)
  have r := mul_nonneg h2.le (sub_nonneg.mpr ht)
  constructor
  · linarith only [p,q,r]
  · intro he
    have hh : A+B=1 := by
      by_contra! g
      have z := mul_pos h2 (sub_pos.mpr (lt_of_le_of_ne ht g))
      linarith only [he,p,q,z]
    have t : (A-B)^2 = 0 := by nlinarith [sq_nonneg (A-B)]
    have s := sq_eq_zero_iff.mp t
    constructor <;> linarith

/-- Squared far-edge inequality for an outer center. -/
theorem far_edges (x y : ℝ) (hw : 1 ≤ x+y) (hr : 1 ≤ x^2+y^2) :
    (1+u)/2 ≤ (x+1/2)^2+(y+1/2)^2-2*u*(x+1/2)*(y+1/2) ∧
    ((1+u)/2 = (x+1/2)^2+(y+1/2)^2-2*u*(x+1/2)*(y+1/2) → x=u ∧ y=u) := by
  have hu := u_bounds.1
  have hp : 0 < u := by linarith [u_bounds.2.1]
  have hq : 0 < 1-u := by linarith [u_bounds.2.2]
  have hr1 : 0 < 1+u := by linarith
  have hd := mul_nonneg hr1.le (sub_nonneg.mpr hr)
  have heq : (x+1/2)^2+(y+1/2)^2-2*u*(x+1/2)*(y+1/2) - (1+u)/2 =
      (1+u)*(x^2+y^2-1)+(1-u*(x+y))*(x+y+1) := by ring
  rcases le_or_gt (x+y) (2*u) with h|h
  · have h1 : 0 ≤ 1-u*(x+y) := by nlinarith [mul_le_mul_of_nonneg_left h hp.le]
    have h2 : 0 < x+y+1 := by linarith
    have h3 := mul_nonneg h1 h2.le
    constructor
    · linarith only [hd,h3,heq]
    · intro g
      have eq : x+y=2*u := by
        by_contra! t
        have hn : 0 < 1-u*(x+y) := by
          nlinarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne h t) hp]
        have z := mul_pos hn h2
        linarith only [hd,z,heq,g]
      have e : x^2+y^2=1 := by
        by_contra! k
        have z := mul_pos hr1 (sub_pos.mpr (lt_of_le_of_ne hr (Ne.symm k)))
        linarith only [z,h3,heq,g]
      have w : (x-y)^2=0 := by nlinarith [sq_nonneg (x-y)]
      have v := sq_eq_zero_iff.mp w
      constructor <;> linarith
  · have z : 0 < (1-u)*((x+y)-2*u)*((x+y)+2*u+2) :=
      mul_pos (mul_pos hq (sub_pos.mpr h)) (by linarith)
    have z' := mul_nonneg hr1.le (sq_nonneg (x-y))
    have hu3 : u^3 = u/2 := by rw [pow_succ, hu]; ring
    constructor
    · linarith only [z,z',hu,hu3]
    · intro g
      exfalso
      linarith only [g,z,z',hu,hu3]

/-- The two forbidden inner corner vertices bound a tilted center in
its edge frame after the first separation argument puts d below 1/2. -/
theorem two_vertices (c s a b : ℝ) (hc : 0 < c) (hc' : c < 1)
    (hs : 0 < s) (hsc : s ≤ c) (hcs : c^2+s^2=1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a^2+b^2<1/4)
    (hp : ¬ (|(c+s)/2-a|<1/2 ∧ |(c-s)/2-b|<1/2))
    (hq : ¬ (|-(c-s)/2-a|<1/2 ∧ |(c+s)/2-b|<1/2)) :
    a^2+b^2 ≤ (1-u)^2 := by
  have ht : a < 1/2 := by nlinarith [sq_nonneg b]
  have hv : b < 1/2 := by nlinarith [sq_nonneg a]
  have hx : a ≤ (c+s-1)/2 := by
    by_contra! g
    exact hp ⟨abs_lt.mpr ⟨by linarith, by linarith⟩,
      abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  have hy : b ≤ (c+s-1)/2 := by
    by_contra! g
    exact hq ⟨abs_lt.mpr ⟨by linarith, by linarith⟩,
      abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  have hmax : c+s ≤ 2*u := by
    nlinarith [sq_nonneg (c-s), u_bounds.1, u_bounds.2.1]
  have ax : a ≤ u-1/2 := by linarith
  have bx : b ≤ u-1/2 := by linarith
  nlinarith only [pow_le_pow_left₀ ha ax 2,pow_le_pow_left₀ hb bx 2,u_bounds.1]

end
end Ten
