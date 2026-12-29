module
public import ElevenPacked
import all ElevenPacked
@[expose] public section

/-! ## Sparse exceptions in a packed min-plus check

Every lane not explicitly marked has to satisfy the packed lower
bound. The list of indices is recompiled to bits by the kernel.
-/
namespace ElevenPilot.Packed

def mark : List ℕ → ℕ
  | [] => 0
  | i::s => 2^(23*i+22) ||| mark s

def masked (n A B c H : ℕ) : Bool :=
  let m := copies n 4194304
  decide (((clean n A + clean n B + copies n c) ||| H) &&& m = m)

def except (n A B : ℕ) (d : ℤ) (s : List ℕ) : Bool :=
  decide (-2097152 ≤ d ∧ d ≤ 2097152) && masked n A B (2097152-d).toNat (mark s)

private theorem mark_mem (s : List ℕ) (i : ℕ)
    (h : (mark s).testBit (23*i+22) = true) : i ∈ s := by
  induction s with
  | nil => simp [mark] at h
  | cons j s ih =>
    simp only [mark,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with h|h
    · exact List.mem_cons.mpr (.inl (by omega))
    · exact List.mem_cons.mpr (.inr (ih h))

private theorem masked_sound (n A B c H : ℕ) (hc : c ≤ 4194304)
    (h : masked n A B c H = true) (i : ℕ) (hi : i < n)
    (h₀ : H.testBit (23*i+22) = false) : 4194304 ≤ digit A i + digit B i + c := by
  induction n generalizing A B H i with
  | zero => omega
  | succ n ih =>
    simp only [masked,decide_eq_true_eq] at h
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
      rw [Nat.and_mod_two_pow,copies_mod n (by decide),Nat.or_mod_two_pow,
        Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hv] at hh
      by_contra! hn
      have b := congrArg (fun x : ℕ => x.testBit 22) hh
      change H.testBit 22 = false at h₀
      rw [Nat.testBit_and,Nat.testBit_or,Nat.testBit_mod_two_pow,
        Nat.testBit_lt_two_pow (show v < 2^22 from hn),h₀] at b
      contradiction
    | succ i =>
      have hh := congrArg (fun x : ℕ => x / 2^23) h
      rw [Nat.and_div_two_pow,copies_div n (by decide),Nat.or_div_two_pow,
        Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt hv,zero_add] at hh
      have hx : (H/2^23).testBit (23*i+22) = false := by
        rwa [Nat.testBit_div_two_pow,show 23*i+22+23=23*(i+1)+22 by omega]
      have result := ih (A/2^23) (B/2^23) (H/2^23)
        (by simpa only [masked,decide_eq_true_eq] using hh) i (by omega) hx
      unfold digit
      rw [show 23*(i+1)=23+23*i by omega,Nat.shiftRight_add,Nat.shiftRight_add,
        Nat.shiftRight_eq_div_pow A 23,Nat.shiftRight_eq_div_pow B 23]
      exact result

theorem except_sound {n A B : ℕ} {d : ℤ} {s : List ℕ}
    (h : except n A B d s = true) {i : ℕ} (hi : i < n)
    (hbad : read A i + read B i < d) : i ∈ s := by
  simp only [except,Bool.and_eq_true,decide_eq_true_eq] at h
  apply mark_mem
  by_contra! hh
  have r := masked_sound _ _ _ _ _ (by omega) h.2 i hi (Bool.eq_false_iff.mpr hh)
  unfold read at hbad
  omega

end ElevenPilot.Packed
