module

public import ThreeTrigData
public import DiskTrig

@[expose] public section

/-!
# Certified trigonometric enclosures on a 1/32-degree mesh

Kernel reduction verifies all 2,881 samples against the rational bounds
in DiskTrig. The endpoints are exact and all other enclosures have
width at most four units in the eighth decimal place.
-/
namespace Twelve.Three
open Real

private def valid (k : ℕ) : Bool :=
  decide (2880 < k) || DiskTrig.check 2880 100000000 k (sample k)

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
private theorem verify_all : verify 12 0 = true := by decide +kernel

private theorem sample_error (k : ℕ) (hk : k ≤ 2880) :
    |(10:ℝ)^8 * cos ((k:ℝ)*(π/(180*32))) - sample k| ≤ 2 := by
  have hv := verify_sound 12 0 verify_all k (Nat.zero_le _) (hk.trans_lt (by decide))
  simp only [valid,decide_eq_false (not_lt.mpr hk), Bool.false_or] at hv
  convert DiskTrig.check_sound _ _ _ _ (by decide) (by decide) hk hv using 1
  norm_num

noncomputable def unit := π/(180*32)

def lower (k : ℕ) : ℕ := if k = 0 then 100000000 else sample k - 2
def upper (k : ℕ) : ℕ := if k = 2880 then 0 else min 100000000 (sample k + 2)

def cosLow (k : ℕ) : ℤ := .ofNat (lower k)
def cosHigh (k : ℕ) : ℤ := .ofNat (upper k)
def sinLow (k : ℕ) : ℤ := cosLow (2880-k)
def sinHigh (k : ℕ) : ℤ := cosHigh (2880-k)

theorem cosLow_le (k : ℕ) (hk : k ≤ 90*32) : (cosLow k : ℝ) ≤ 10^8 * cos (k*unit) := by
  have h := abs_le.mp (sample_error k hk)
  simp only [cosLow,Int.ofNat_eq_natCast,Int.cast_natCast,lower,unit]
  split
  · subst k; norm_num
  · rcases le_total 2 (sample k) with hs | hs
    · rw [Nat.cast_sub hs]
      norm_num
      linarith only [h.1]
    · have hk' : (k:ℝ) ≤ 90*32 := by exact_mod_cast hk
      rw [Nat.sub_eq_zero_of_le hs,Nat.cast_zero]
      have hp : 0 ≤ (k:ℝ) * (π/(180*32)) := by positivity
      refine mul_nonneg (by norm_num) (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],?_⟩)
      linarith only [mul_le_mul_of_nonneg_right hk' pi_pos.le]

theorem le_cosHigh (k : ℕ) (hk : k ≤ 90*32) : 10^8 * cos (k*unit) ≤ (cosHigh k : ℝ) := by
  have h := abs_le.mp (sample_error k hk)
  simp only [cosHigh,Int.ofNat_eq_natCast,Int.cast_natCast,upper,unit]
  split
  · subst k
    rw [show (↑(2880:ℕ):ℝ) * (π/(180*32)) = π/2 by push_cast; ring,cos_pi_div_two]
    norm_num
  · rw [Nat.cast_min,Nat.cast_add]
    apply le_min
    · norm_num
      linarith only [cos_le_one ((k:ℝ)*(π/(180*32)))]
    · norm_num
      linarith only [h.2]

private theorem complement (k : ℕ) (hk : k ≤ 90*32) :
    cos ((↑(2880-k:ℕ):ℝ)*unit) = sin (k*unit) := by
  rw [Nat.cast_sub (show k ≤ 2880 from hk),← cos_pi_div_two_sub ((k:ℝ)*unit)]
  congr 1
  unfold unit
  push_cast
  ring

theorem sinLow_le (k : ℕ) (hk : k ≤ 90*32) : (sinLow k : ℝ) ≤ 10^8 * sin (k*unit) := by
  rw [sinLow,← complement k hk]
  exact cosLow_le _ (Nat.sub_le _ _)

theorem le_sinHigh (k : ℕ) (hk : k ≤ 90*32) : 10^8 * sin (k*unit) ≤ (sinHigh k : ℝ) := by
  rw [sinHigh,← complement k hk]
  exact le_cosHigh _ (Nat.sub_le _ _)

end Twelve.Three
