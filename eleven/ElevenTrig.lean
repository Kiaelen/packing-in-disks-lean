module
public import ElevenTransfer
public import ElevenTrigData
public import DiskTrig
@[expose] public section

/-! ## Trigonometric values at a resolution of 1/1024 degree

The angle addition rule reduces 92,161 quarter-turn samples to 865
cosines with checked rational enclosures.
-/
namespace ElevenPilot
open Real Twelve
namespace Trig

private def valid (k : ℕ) : Bool :=
  decide (384 < k) ||
  (DiskTrig.check 92160 (10^11) (240*k) (sample k) &&
   (decide (239 < k) ||
     (DiskTrig.check 92160 (10^11) k (sample (385+k)) &&
      DiskTrig.check 92160 (10^11) (92160-k) (sample (625+k)))))

private def verify : ℕ → ℕ → Bool
  | 0, b => valid b
  | n+1, b => verify n b && verify n (b + 2^n)

private theorem verify_sound (n b : ℕ) (hv : verify n b = true)
    (k : ℕ) (hl : b ≤ k) (hu : k < b + 2^n) : valid k = true := by
  induction n generalizing b with
  | zero =>
    rw [pow_zero] at hu
    rwa [show k = b by omega,←verify.eq_1]
  | succ n ih =>
    rw [verify,Bool.and_eq_true] at hv
    rw [pow_succ] at hu
    rcases lt_or_ge k (b+2^n) with h | h
    · exact ih b hv.1 hl h
    · exact ih _ hv.2 h (by omega)

set_option maxHeartbeats 30000000 in
private theorem verify_all : verify 9 0 = true := by decide +kernel

private theorem sound {k n : ℕ} (hk : k ≤ 92160)
    (hc : DiskTrig.check 92160 (10^11) k n = true) :
    |10^11*cos (k*turnUnit)-(n:ℝ)| ≤ 2 := by
  convert DiskTrig.check_sound 92160 (10^11) _ _ (by decide) (by decide) hk hc using 1
  norm_num [turnUnit]

private theorem high {k : ℕ} (hk : k ≤ 384) :
    |10^11*cos ((240:ℝ)*k*turnUnit)-(sample k:ℝ)| ≤ 2 := by
  have h := verify_sound 9 0 verify_all k (Nat.zero_le _) (by norm_num; omega)
  simp only [valid,decide_eq_false (not_lt.mpr hk),Bool.false_or,Bool.and_eq_true] at h
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using sound (by omega) h.1

private theorem high_sin {k : ℕ} (hk : k ≤ 384) :
    |10^11*sin ((240:ℝ)*k*turnUnit)-(sample (384-k):ℝ)| ≤ 2 := by
  have h := high (show 384-k ≤ 384 by omega)
  rw [Nat.cast_sub hk,show 240*((384:ℕ)- (k:ℝ))*turnUnit = π/2-240*k*turnUnit by
    unfold turnUnit; push_cast; ring,cos_pi_div_two_sub] at h
  exact h

private theorem residual {k : ℕ} (hk : k ≤ 239) :
    |10^11*cos (k*turnUnit)-(sample (385+k):ℝ)| ≤ 2 ∧
    |10^11*sin (k*turnUnit)-(sample (625+k):ℝ)| ≤ 2 := by
  have h := verify_sound 9 0 verify_all k (Nat.zero_le _) (by norm_num; omega)
  simp only [valid,decide_eq_false (not_lt.mpr hk),decide_eq_false
    (show ¬384 < k by omega),Bool.false_or,Bool.and_eq_true] at h
  refine ⟨sound (by omega) h.2.1,?_⟩
  have hs := sound (by omega) h.2.2
  rw [Nat.cast_sub (by omega : k ≤ 92160),show ((92160:ℕ)-(k:ℝ))*turnUnit = π/2-k*turnUnit by
    unfold turnUnit; push_cast; ring,cos_pi_div_two_sub] at hs
  exact hs

def quarter (k : ℕ) : ℕ :=
  let q := k / 240
  let r := k % 240
  (sample q * sample (385+r) - sample (384-q) * sample (625+r)) / 10^12

private theorem product {x y : ℝ} {a b : ℕ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (ha : |10^11*x-(a:ℝ)| ≤ 2) (hb : |10^11*y-(b:ℝ)| ≤ 2) :
    |10^22*(x*y)-(↑(a*b:ℕ):ℝ)| ≤ 5*10^11 := by
  have h1 := mul_le_mul ha hy (abs_nonneg _) (by norm_num)
  have h2 := mul_le_mul (show |(a:ℝ)| ≤ 10^11+2 by
    rw [abs_of_nonneg (by positivity)]; linarith only [(abs_le.mp ha).1,(abs_le.mp hx).2])
    hb (abs_nonneg _) (by norm_num)
  rw [←abs_mul] at h1 h2
  rw [Nat.cast_mul,abs_le]
  constructor <;> linarith only [(abs_le.mp h1).1,(abs_le.mp h1).2,(abs_le.mp h2).1,(abs_le.mp h2).2]

private theorem round (x : ℝ) (a b : ℕ) (hx : 0 ≤ x)
    (h : |10^22*x-((a:ℝ)-b)| ≤ 10^12) :
    |(↑((a-b)/10^12:ℕ):ℝ)-10^10*x| ≤ 10 := by
  have ha := abs_le.mp h
  rcases le_total b a with hh|hh
  · have hl : (↑((a-b)/10^12:ℕ):ℝ)*10^12 ≤ ↑(a-b : ℕ) := by
      exact_mod_cast Nat.div_mul_le_self (a-b) (10^12)
    have hu : (↑(a-b:ℕ):ℝ) < (↑((a-b)/10^12:ℕ)+1:ℝ)*10^12 := by
      exact_mod_cast (Nat.div_lt_iff_lt_mul (by decide : 0 < 10^12)).mp (Nat.lt_succ_self _)
    rw [Nat.cast_sub hh] at hl hu
    rw [abs_le]
    constructor <;> linarith only [ha.1,ha.2,hl,hu]
  · have he : (a:ℝ) ≤ b := by exact_mod_cast hh
    rw [Nat.sub_eq_zero_of_le hh,Nat.zero_div,Nat.cast_zero,abs_le]
    constructor <;> linarith only [ha.2,hx,he]

theorem quarter_ok {k : ℕ} (hk : k ≤ 92160) :
    |(quarter k:ℝ)-10^10*cos (k*turnUnit)| ≤ 10 := by
  let q := k/240
  let r := k%240
  have hq : q ≤ 384 := by unfold q; omega
  have hr : r ≤ 239 := by unfold r; omega
  have he : (k:ℝ)*turnUnit = 240*q*turnUnit+r*turnUnit := by
    rw [←add_mul,←Nat.cast_ofNat (n:=240),←Nat.cast_mul,←Nat.cast_add,Nat.div_add_mod]
  obtain ⟨hc,hs⟩ := residual hr
  have h₁ := product (abs_cos_le_one _) (abs_cos_le_one _) (high hq) hc
  have h₂ := product (abs_sin_le_one _) (abs_sin_le_one _) (high_sin hq) hs
  apply round
  · have hh : (k:ℝ) ≤ 92160 := by exact_mod_cast hk
    apply cos_nonneg_of_mem_Icc
    unfold turnUnit
    constructor <;> linarith only [mul_le_mul_of_nonneg_right hh pi_pos.le,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) pi_pos.le,pi_pos]
  · rw [he,cos_add,abs_le]
    change _ ≤ 10^22*_ - ((↑(sample q * sample (385+r)):ℝ) - ↑(sample (384-q) * sample (625+r))) ∧ _
    unfold q r at *
    constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,(abs_le.mp h₂).2]

end Trig

def turnCos (k : ℕ) : ℤ :=
  if k ≤ 92160 then .ofNat (Trig.quarter k) else -Int.ofNat (Trig.quarter (184320-k))

def turnSin (k : ℕ) : ℤ :=
  if k ≤ 92160 then .ofNat (Trig.quarter (92160-k)) else .ofNat (Trig.quarter (k-92160))

theorem turnCos_ok {k : ℕ} (hk : k ≤ 184320) :
    |(turnCos k:ℝ)-10^10*cos (k*turnUnit)| ≤ 10 := by
  unfold turnCos
  split
  · next h => simpa only [Int.ofNat_eq_natCast, Int.cast_natCast] using Trig.quarter_ok h
  · have he := Trig.quarter_ok (show 184320-k ≤ 92160 by omega)
    rw [Nat.cast_sub hk,show ((184320:ℕ)-(k:ℝ))*turnUnit=π-k*turnUnit by
      unfold turnUnit; push_cast; ring,cos_pi_sub] at he
    rw [Int.cast_neg,Int.ofNat_eq_natCast, Int.cast_natCast,←abs_neg]
    rw [show -(-(↑(Trig.quarter (184320-k)):ℝ)-10^10*cos (k*turnUnit))=
      ↑(Trig.quarter (184320-k))-10^10* -cos (k*turnUnit) by ring]
    exact he

theorem turnSin_ok {k : ℕ} (hk : k ≤ 184320) :
    |(turnSin k:ℝ)-10^10*sin (k*turnUnit)| ≤ 10 := by
  unfold turnSin
  split
  · next h =>
      have he := Trig.quarter_ok (show 92160-k ≤ 92160 by omega)
      rw [Nat.cast_sub h,show ((92160:ℕ)-(k:ℝ))*turnUnit=π/2-k*turnUnit by
        unfold turnUnit; push_cast; ring,cos_pi_div_two_sub] at he
      simpa only [Int.ofNat_eq_natCast, Int.cast_natCast] using he
  · have he := Trig.quarter_ok (show k-92160 ≤ 92160 by omega)
    rw [Nat.cast_sub (by omega : 92160 ≤ k),show ((k:ℝ)-(92160:ℕ))*turnUnit=k*turnUnit-π/2 by
      unfold turnUnit; push_cast; ring,cos_sub_pi_div_two] at he
    simpa only [Int.ofNat_eq_natCast, Int.cast_natCast] using he

end ElevenPilot
