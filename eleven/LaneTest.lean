module
public import Mathlib.Data.Nat.Basic

@[expose] public section
/-!
# Parallel tests of integer inequalities

Twenty bits are allocated to each entry. A pair of entries of sixteen
bits each and a bias below 2^19 cannot carry into the next entry.
No hypotheses on the higher unused entries are needed.
-/
namespace LaneTest

def atLane (a i : ℕ) : ℕ := (a >>> (20*i)) &&& 1048575
def ones (n : ℕ) : ℕ := (2^(20*n)-1)/1048575
def clean (a n : ℕ) : Bool :=
  decide (a &&& (1048575 * ones n) = a &&& (65535 * ones n))
def flags (a b target n : ℕ) : ℕ :=
  (a+b+((524288-target)*ones n)) &&& (524288*ones n)
def full (mask n : ℕ) : Bool := decide (mask = 524288 * ones n)

theorem atLane_div (a i : ℕ) : atLane a i = (a / 2^(20*i)) % 1048576 := by
  rw [atLane,Nat.shiftRight_eq_div_pow]
  exact Nat.and_two_pow_sub_one_eq_mod _ 20

theorem atLane_and (a b i : ℕ) : atLane (a &&& b) i = atLane a i &&& atLane b i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [atLane,Nat.testBit_shiftRight,Nat.testBit_and]
  cases (a.testBit (20*i+j)) <;> cases (b.testBit (20*i+j)) <;>
    cases ((1048575:ℕ).testBit j) <;> rfl

theorem atLane_zero (a : ℕ) : atLane a 0 = a % 1048576 := by
  simp only [atLane_div,Nat.mul_zero,Nat.pow_zero,Nat.div_one]

theorem atLane_succ (a i : ℕ) : atLane a (i+1) = atLane (a/1048576) i := by
  rw [atLane_div,atLane_div,Nat.div_div_eq_div_mul,Nat.mul_succ,Nat.add_comm (20*i),
    Nat.pow_add]

private theorem ones_spec (n : ℕ) : 2^(20*n) = 1048575 * ones n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ones,Nat.mul_succ,Nat.pow_add,ih,show (2:ℕ)^20 = 1048576 from rfl]
    omega

theorem ones_succ (n : ℕ) : ones (n+1) = 1048576 * ones n + 1 := by
  have hi := ones_spec (n+1)
  rw [Nat.mul_succ,Nat.pow_add,ones_spec,show (2:ℕ)^20 = 1048576 from rfl] at hi
  omega

private theorem split (n w : ℕ) : w * ones (n+1) = 1048576 * (w * ones n) + w := by
  rw [ones_succ,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm w 1048576]

theorem atLane_repeat {w n i : ℕ} (hw : w < 1048576) (hi : i<n) :
    atLane (w*ones n) i = w := by
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n => rw [atLane_zero,split]; omega
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [atLane_succ,split,show (1048576 * (w*ones n) + w) / 1048576 = w*ones n by omega]
      exact ih (by omega)

theorem clean_sound {a n i : ℕ} (h : clean a n = true) (hi : i<n) :
    atLane a i < 65536 := by
  rw [clean,decide_eq_true_eq] at h
  have he := congrArg (fun x => atLane x i) h
  change atLane (a &&& (1048575*ones n)) i = atLane (a &&& (65535*ones n)) i at he
  rw [atLane_and,atLane_and,atLane_repeat (by decide) hi,atLane_repeat (by decide) hi] at he
  have h20 : atLane a i &&& 1048575 = atLane a i := by
    apply Nat.and_two_pow_sub_one_of_lt_two_pow (n:=20)
    rw [atLane_div]
    exact Nat.mod_lt _ (by decide)
  have h16 : atLane a i &&& 65535 = atLane a i % 65536 :=
    Nat.and_two_pow_sub_one_eq_mod _ 16
  rw [h20,h16] at he
  omega

theorem lane19 (a i : ℕ) : (atLane a i).testBit 19 = a.testBit (20*i+19) := by
  rw [atLane,Nat.testBit_and,Nat.testBit_shiftRight]
  exact Bool.and_true _

private theorem add_bias {a b w n i : ℕ}
    (ha : ∀ j, j<n → atLane a j < 65536) (hb : ∀ j, j<n → atLane b j < 65536)
    (hw : w ≤ 524288) (hi : i<n) :
    atLane (a+b+w*ones n) i = atLane a i + atLane b i + w := by
  induction i generalizing a b n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      have aa := ha 0 (Nat.zero_lt_succ _)
      have bb := hb 0 (Nat.zero_lt_succ _)
      rw [atLane_zero] at aa bb
      rw [atLane_zero,atLane_zero,atLane_zero,split]
      omega
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have aa := ha 0 (Nat.zero_lt_succ _)
      have bb := hb 0 (Nat.zero_lt_succ _)
      rw [atLane_zero] at aa bb
      have head : (a+b+w*ones (n+1))/1048576 = a/1048576+b/1048576+w*ones n := by
        rw [split]; omega
      rw [atLane_succ,head,atLane_succ,atLane_succ]
      apply ih _ _ (by omega)
      · intro j hj
        rw [← atLane_succ]
        exact ha _ (by omega)
      · intro j hj
        rw [← atLane_succ]
        exact hb _ (by omega)

theorem flags_sound {a b target n i : ℕ}
    (ha : clean a n = true) (hb : clean b n = true) (ht : target < 262144) (hi : i<n)
    (h : (flags a b target n).testBit (20*i+19) = true) :
    target ≤ atLane a i + atLane b i := by
  rw [flags,Nat.testBit_and,Bool.and_eq_true] at h
  have hf := h.1
  rw [← lane19,add_bias (fun _ hj => clean_sound ha hj)
    (fun _ hj => clean_sound hb hj) (by omega) hi,Nat.testBit_eq_decide_div_mod_eq,
    decide_eq_true_eq,show (2:ℕ)^19 = 524288 from rfl] at hf
  omega

theorem full_sound {mask n i : ℕ} (h : full mask n = true) (hi : i<n) :
    mask.testBit (20*i+19) = true := by
  rw [full,decide_eq_true_eq] at h
  rw [h,← lane19,atLane_repeat (by decide) hi]
  rfl

end LaneTest
