module
public import PulseQuadratic
public import PulseBlock
@[expose] public section

/-! ## Fixed-point form of the quadratic Bernstein test -/
namespace ElevenPilot.Badge.Pulse
open Real Twelve Twelve.Three Pressure
set_option maxHeartbeats 2400000

def allowance (i : ℤ) := (if 0 ≤ i then i*1704423097 else i*1704423098)*(6*10^11)

def funds (u y i k : ℤ) : Bool :=
  let b := allowance i - 1712*u*(6*10^17)
  let a := (10^7-171*y)*k*(6*10^12)
  let d := 171*(y*k-2820000*u)*k^2
  decide (0 ≤ k ∧ (786000 ≤ k ∨ (15800+u)*10^8 ≤ 89*y*k) ∧
    0 < b ∧ a < 2*b ∧ a+d < b)

def paid (x y t : Span) (i k : ℤ) : Bool :=
  decide (-20000 ≤ y.lo) && funds (x.hi-50000) (y.lo+50000) (i-32*t.hi) k

theorem allowance_le (i : ℤ) : (allowance i:ℝ) ≤ 6*10^25*tick i := by
  unfold allowance tick turnUnit
  split
  · next hi =>
    have hu : (0:ℝ) ≤ i := by exact_mod_cast hi
    push_cast
    linarith only [mul_le_mul_of_nonneg_left pi_gt_d20.le hu,hu]
  · next hi =>
    have hu : (i:ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hi).le
    push_cast
    linarith only [mul_le_mul_of_nonpos_left pi_lt_d20.le hu,hu]

theorem funded_ok {u y i k : ℤ} (h : funds u y i k = true) :
    Funded ((u:ℝ)/100000) ((y:ℝ)/100000) ((k:ℝ)/1000000) (tick i) := by
  unfold funds at h
  dsimp only at h
  replace h := of_decide_eq_true h
  obtain ⟨hk,h₀,h₁,h₂,h₃⟩ := h
  have hu := allowance_le i
  constructor
  · exact div_nonneg (Int.cast_nonneg hk) (by norm_num)
  · rcases h₀ with h₀|h₀
    · left
      have h : (786000:ℝ) ≤ k := by exact_mod_cast h₀
      linarith only [h]
    right
    have h := (Int.cast_le (R:=ℝ)).mpr h₀
    push_cast at h
    linarith only [h]
  · have h := (Int.cast_lt (R:=ℝ)).mpr h₁
    push_cast at h
    linarith only [h,hu]
  · have h := (Int.cast_lt (R:=ℝ)).mpr h₂
    push_cast at h
    unfold firstCoef
    linarith only [h,hu]
  · have h := (Int.cast_lt (R:=ℝ)).mpr h₃
    push_cast at h
    unfold firstCoef secondCoef
    linarith only [h,hu]

theorem paid_sound {x y t : Span} {X Y p r v A B e f : ℝ} {i k : ℤ}
    (s : Scene X Y p r v A B e f) (hp : tick i ≤ gain e B v)
    (hx : x.Has (100000*X)) (hy : y.Has (100000*Y)) (ht : t.Angle v)
    (h : paid x y t i k = true) : False := by
  rw [paid,Bool.and_eq_true,decide_eq_true_eq] at h
  have h₁ : -(20000:ℝ) ≤ y.lo := by exact_mod_cast h.1
  have hh := s.paid (funded_ok h.2) (by push_cast;linarith only [hx.2])
    (by push_cast;linarith only [hy.1]) (by push_cast;linarith only [h₁])
  have hu := ht.2
  unfold unit at hu
  unfold tick turnUnit at hh hp
  push_cast at hh
  linarith only [hu,hh,hp]

end ElevenPilot.Badge.Pulse
