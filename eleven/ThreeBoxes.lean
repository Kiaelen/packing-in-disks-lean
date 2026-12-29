module

public import ThreeTrig
public import ThreeRange
public import ThreeSat

@[expose] public section
/-!
# Fixed-point forms for rotated center boxes

Angles have unit π/5760. Coordinates are scaled by 10⁵. The integer
forms below include the additional 10⁸ scale in the trig table.
-/
namespace Twelve.Three
open Real
noncomputable section

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

theorem angle_unit : unit * 5760 = π := by unfold unit; ring

theorem unit_pos : 0 < unit := by unfold unit; positivity

theorem angle_limit {k : ℕ} (hk : k ≤ 2880) : (k : ℝ) * unit ≤ π/2 := by
  have e := mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℝ)).mpr hk) unit_pos.le
  push_cast at e
  linarith only [e,angle_unit]

/-- A closed box in a square's local coordinate chart. -/
structure Cell where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def Fits (w : Cell) (q : Square) : Prop :=
  (w.a:ℝ) ≤ 100000*q.a ∧ (w.b:ℝ) ≤ 100000*q.b ∧
  100000*q.a ≤ (w.c:ℝ) ∧ 100000*q.b ≤ (w.d:ℝ)

def Cell.turn (w : Cell) : Cell := ⟨-w.d,w.a,-w.b,w.c⟩

def turn (q : Square) : Square := ⟨-q.b,q.a,q.θ-π/2⟩

theorem Fits.turn {w : Cell} {q : Square} (e : Fits w q) : Fits w.turn (Three.turn q) := by
  simp only [Fits,Cell.turn,Three.turn,Int.cast_neg,mul_neg,neg_le_neg_iff]
  exact ⟨e.2.2.2,e.1,e.2.1,e.2.2.1⟩

theorem turn_inside (q : Square) (p : Point) : (turn q).inside p ↔ q.inside p := by
  simp only [Square.inside,turn,frame,cos_sub,sin_sub,sin_pi_div_two,cos_pi_div_two,mul_zero,
    mul_one,zero_add,zero_sub]
  rw [show p.1*sin q.θ+p.2*(-cos q.θ)- -q.b = -(p.2*cos q.θ-p.1*sin q.θ-q.b) by ring,
    show p.2*sin q.θ-p.1*(-cos q.θ)-q.a = p.1*cos q.θ+p.2*sin q.θ-q.a by ring,
    abs_neg,and_comm]

def lowForm (x y : ℤ) (t : ℕ) : ℤ :=
  x*(if x<0 then cosHigh t else cosLow t) +
  y*(if y<0 then sinHigh t else sinLow t)

def highForm (x y : ℤ) (t : ℕ) : ℤ :=
  x*(if x<0 then cosLow t else cosHigh t) +
  y*(if y<0 then sinLow t else sinHigh t)

theorem lowForm_le (x y : ℤ) (t : ℕ) (ht : t ≤ 2880) :
    (lowForm x y t : ℝ) ≤ 10^8*((x:ℝ)*cos (t*unit)+(y:ℝ)*sin (t*unit)) := by
  have hs (x l u : ℤ) (s : ℝ) (hl : (l:ℝ) ≤ 10^8*s) (hu : 10^8*s ≤ (u:ℝ)) :
      ((x*(if x<0 then u else l) : ℤ) : ℝ) ≤ (x:ℝ)*(10^8*s) := by
    rw [Int.cast_mul]
    split
    · next h => exact mul_le_mul_of_nonpos_left hu ((Int.cast_lt_zero.mpr h).le)
    · next h => exact mul_le_mul_of_nonneg_left hl (Int.cast_nonneg (not_lt.mp h))
  rw [lowForm,Int.cast_add]
  linarith only [hs x _ _ _ (cosLow_le t ht) (le_cosHigh t ht),
    hs y _ _ _ (sinLow_le t ht) (le_sinHigh t ht)]

theorem le_highForm (x y : ℤ) (t : ℕ) (ht : t ≤ 2880) :
    10^8*((x:ℝ)*cos (t*unit)+(y:ℝ)*sin (t*unit)) ≤ (highForm x y t : ℝ) := by
  have hs (x l u : ℤ) (s : ℝ) (hl : (l:ℝ) ≤ 10^8*s) (hu : 10^8*s ≤ (u:ℝ)) :
      (x:ℝ)*(10^8*s) ≤ ((x*(if x<0 then l else u) : ℤ) : ℝ) := by
    rw [Int.cast_mul]
    split
    · next h => exact mul_le_mul_of_nonpos_left hl ((Int.cast_lt_zero.mpr h).le)
    · next h => exact mul_le_mul_of_nonneg_left hu (Int.cast_nonneg (not_lt.mp h))
  rw [highForm,Int.cast_add]
  linarith only [hs x _ _ _ (cosLow_le t ht) (le_cosHigh t ht),
    hs y _ _ _ (sinLow_le t ht) (le_sinHigh t ht)]

/-- Test a strict upper bound on an interval starting at zero. -/
def clearForm (x y z : ℤ) (k : ℕ) : Bool :=
  decide (x < z ∧ (((x ≤ 0 ∨ y ≤ 0) ∧ y < z) ∨
    (0 ≤ z ∧ x*x + y*y < z*z) ∨
    (highForm x y k < z*100000000 ∧
      (x ≤ 0 ∨ y ≤ 0 ∨ x*sinHigh k ≤ y*cosLow k))))

theorem clearForm_lt {x y z : ℤ} {k : ℕ} {t : ℝ} (hk : k ≤ 2880)
    (ht : 0 ≤ t) (hu : t ≤ k*unit) (h : clearForm x y z k = true) :
    (x:ℝ)*cos t+(y:ℝ)*sin t < (z:ℝ) := by
  rw [clearForm,decide_eq_true_eq] at h
  have hz : (x:ℝ)<z := Int.cast_lt.mpr h.1
  have hup := angle_limit hk
  rcases h.2 with ⟨hx,hy⟩ | ⟨hn,h⟩ | ⟨hf,h⟩
  · apply form_upper ⟨ht,hu.trans hup, le_rfl⟩ hz
    · simpa only [cos_pi_div_two,sin_pi_div_two,mul_zero,mul_one,zero_add] using
        (Int.cast_lt (R:=ℝ)).mpr hy
    · rcases hx with h|h
      · exact .inl (Int.cast_nonpos.mpr h)
      · exact .inr (.inl (Int.cast_nonpos.mpr h))
  · have hv := (Int.cast_lt (R:=ℝ)).mpr h
    push_cast at hv
    have hn' := (Int.cast_nonneg (R:=ℝ)) hn
    by_contra! hh
    have e : ((x:ℝ)*cos t+(y:ℝ)*sin t)^2 + ((x:ℝ)*sin t-(y:ℝ)*cos t)^2 =
        (x:ℝ)^2 + (y:ℝ)^2 := by
      linear_combination ((x:ℝ)^2+(y:ℝ)^2)*sin_sq_add_cos_sq t
    linarith only [e,hv,pow_le_pow_left₀ hn' hh 2,sq_nonneg ((x:ℝ)*sin t-(y:ℝ)*cos t)]
  · apply form_upper ⟨ht,hu,hup⟩ hz
    · have hf' := (Int.cast_lt (R:=ℝ)).mpr hf
      push_cast at hf'
      linarith only [hf',le_highForm x y k hk]
    · by_cases hx : x ≤ 0
      · exact .inl (Int.cast_nonpos.mpr hx)
      by_cases hy : y ≤ 0
      · exact .inr (.inl (Int.cast_nonpos.mpr hy))
      refine .inr (.inr (.inl ?_))
      have he := (Int.cast_le (R:=ℝ)).mpr ((h.resolve_left hx).resolve_left hy)
      push_cast at he
      linarith only [he,
        mul_le_mul_of_nonneg_left (le_sinHigh k hk) ((Int.cast_nonneg (R:=ℝ)) (le_of_not_ge hx)),
        mul_le_mul_of_nonneg_left (cosLow_le k hk) ((Int.cast_nonneg (R:=ℝ)) (le_of_not_ge hy))]
