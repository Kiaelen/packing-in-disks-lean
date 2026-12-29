module
public import ElevenPacked
import all ElevenPacked
@[expose] public section

/-! ## Checking simultaneous lower bounds between two packed arrays -/
namespace ElevenPilot.Packed

def flip (n A : ℕ) : ℕ := copies n 2097151 - clean n A

def dom (n A B : ℕ) : Bool := check n (flip n A) B (-1)

private theorem fits (n A : ℕ) : clean n A ≤ copies n 2097151 := by
  unfold clean
  exact Nat.and_le_right

private theorem flip_succ (n A : ℕ) :
    flip (n+1) A = 2097151 - digit A 0 + 8388608*flip n (A/2^23) := by
  rw [flip,copies_succ,clean_succ,flip,Nat.mul_sub]
  have h := digit_lt A 0
  have h' := fits n (A/2^23)
  omega

private theorem flip_digit (n A : ℕ) (i : ℕ) (hi : i < n) :
    digit (flip n A) i + digit A i = 2097151 := by
  induction n generalizing A i with
  | zero => omega
  | succ n ih =>
    rw [flip_succ]
    have h := digit_lt A 0
    have h₀ : 2097151-digit A 0 < 8388608 := by omega
    cases i with
    | zero =>
      rw [digit,mul_zero,Nat.shiftRight_zero]
      change ((2097151-digit A 0 + 8388608*flip n (A/2^23)) &&& (2^21-1))+_ = _
      rw [Nat.and_two_pow_sub_one_eq_mod]
      rw [show (8388608:ℕ)=2^21*4 by decide,mul_assoc,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]
      omega
    | succ i =>
      unfold digit at h₀ ⊢
      rw [show 23*(i+1)=23+23*i by omega,Nat.shiftRight_add,Nat.shiftRight_add,
        Nat.shiftRight_eq_div_pow _ 23,Nat.shiftRight_eq_div_pow A 23,
        show (2:ℕ)^23=8388608 by decide,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt h₀,zero_add]
      exact ih (A/2^23) i (by omega)

theorem dom_sound {n A B : ℕ} (h : dom n A B = true) (i : ℕ) (hi : i < n) :
    read A i ≤ read B i := by
  have e := flip_digit n A i hi
  have v := check_sound h i hi
  unfold read at *
  omega

end ElevenPilot.Packed
