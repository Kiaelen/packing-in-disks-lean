module
public import DiskTwelveCore
@[expose] public section

/-!
# Simultaneous verification of many min-plus inequalities

A packed natural number holds one signed 21-bit integer per 23-bit
lane. Masking the two high bits before addition prevents interference
between neighboring lanes, including for untrusted table contents.
A single masked equality checks all summands against a common bound.
-/
namespace ElevenPilot.Packed

def digit (A i : ℕ) : ℕ := (A >>> (23*i)) &&& 2097151
def read (A i : ℕ) : ℤ := (digit A i : ℤ)-1048576

def copies (n c : ℕ) : ℕ := ((8388608^n-1)/8388607)*c
def clean (n A : ℕ) : ℕ := A &&& copies n 2097151
def test (n A B c : ℕ) : Bool :=
  let m := copies n 4194304
  decide ((clean n A + clean n B + copies n c) &&& m = m)

def check (n A B : ℕ) (d : ℤ) : Bool :=
  decide (-2097152 ≤ d ∧ d ≤ 2097152) && test n A B (2097152-d).toNat

private theorem copies_succ (n c : ℕ) :
    copies (n+1) c = c + 8388608 * copies n c := by
  unfold copies
  have h : 8388608^(n+1)-1 = 8388607 + 8388608*(8388608^n-1) := by
    rw [pow_succ]
    have hp : 0 < 8388608^n := by positivity
    omega
  rw [h,show 8388608 = (1:ℕ)+8388607 by decide]
  rw [show 8388607+(1+8388607)*((1+8388607)^n-1) =
    ((1+8388607)^n-1) + 8388607*(1+((1+8388607)^n-1)) by ring,
    Nat.add_mul_div_left _ _ (by decide : 0 < 8388607)]
  have div : 8388607 ∣ ((1+8388607:ℕ)^n-1) := by
    clear h
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      obtain ⟨m,hm⟩ := ih
      refine ⟨1+(1+8388607)*m,?_⟩
      have hp : 0 < (1+8388607:ℕ)^n := by positivity
      omega
  have h₁ := Nat.mul_div_cancel_left' div
  have h₂ : ((1+8388607)^n-1) / 8388607 + (1+((1+8388607)^n-1)) =
      1+(1+8388607)*(((1+8388607)^n-1) / 8388607) := by omega
  rw [h₂]
  ring

private theorem copies_mod {c : ℕ} (n : ℕ) (h : c < 8388608) :
    copies (n+1) c % 2^23 = c := by
  rw [copies_succ,show (2:ℕ)^23=8388608 by decide,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]

private theorem copies_div {c : ℕ} (n : ℕ) (h : c < 8388608) :
    copies (n+1) c / 2^23 = copies n c := by
  rw [copies_succ,show (2:ℕ)^23=8388608 by decide,
    Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt h,zero_add]

private theorem digit_lt (A i : ℕ) : digit A i < 2097152 :=
  lt_of_le_of_lt Nat.and_le_right (by decide)

private theorem clean_succ (n A : ℕ) :
    clean (n+1) A = digit A 0 + 8388608*clean n (A / 2^23) := by
  have hdiv : clean (n+1) A / 2^23 = clean n (A / 2^23) := by
    rw [clean,Nat.and_div_two_pow,copies_div n (by decide),clean]
  have hmod : clean (n+1) A % 2^23 = digit A 0 := by
    rw [clean,Nat.and_mod_two_pow,copies_mod n (by decide),digit,mul_zero,Nat.shiftRight_zero]
    change (A % 2^23) &&& (2^21-1)=A &&& (2^21-1)
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by decide : 21 ≤ 23))
  have he := Nat.mod_add_div (clean (n+1) A) (2^23)
  rw [hmod,hdiv] at he
  exact he.symm

private theorem test_sound (n A B c : ℕ) (hc : c ≤ 4194304)
    (h : test n A B c = true) (i : ℕ) (hi : i < n) :
    4194304 ≤ digit A i + digit B i + c := by
  induction n generalizing A B i with
  | zero => omega
  | succ n ih =>
    simp only [test,decide_eq_true_eq] at h
    rw [clean_succ,clean_succ,copies_succ n c] at h
    let v := digit A 0+digit B 0+c
    let W := clean n (A/2^23)+clean n (B/2^23)+copies n c
    have he : digit A 0+8388608*clean n (A/2^23)+(digit B 0+8388608*clean n (B/2^23))+
        (c+8388608*copies n c) = v+2^23*W := by unfold v W; ring
    rw [he] at h
    have hv : v < 2^23 := by unfold v; have := digit_lt A 0; have := digit_lt B 0; omega
    cases i with
    | zero =>
      have hh := congrArg (fun x : ℕ => x % 2^23) h
      rw [Nat.and_mod_two_pow,copies_mod n (by decide),Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hv] at hh
      exact hh.ge.trans Nat.and_le_left
    | succ i =>
      have hh := congrArg (fun x : ℕ => x / 2^23) h
      rw [Nat.and_div_two_pow,copies_div n (by decide),Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt hv,zero_add] at hh
      have result := ih (A/2^23) (B/2^23) (by simpa only [test,decide_eq_true_eq] using hh) i (by omega)
      unfold digit
      rw [show 23*(i+1)=23+23*i by omega,Nat.shiftRight_add,Nat.shiftRight_add,
        Nat.shiftRight_eq_div_pow A 23,Nat.shiftRight_eq_div_pow B 23]
      exact result

theorem check_sound {n A B : ℕ} {d : ℤ} (h : check n A B d = true) (i : ℕ) (hi : i < n) :
    d ≤ read A i + read B i := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  have hh := test_sound _ _ _ _ (by omega) h.2 i hi
  unfold read
  omega

end ElevenPilot.Packed
