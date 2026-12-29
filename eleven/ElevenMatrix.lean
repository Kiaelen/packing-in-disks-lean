module
public import ElevenTransfer
public import ElevenPacked
public import Mathlib.Data.Nat.Find
@[expose] public section

/-!
## Certified min-plus propagation on symmetric signed height bins

Rows are packed certificates for the smallest possible angle changes
at a square, given two lower bounds on its inward support heights.
Indices under reflection are complementary. Intervals may overlap.
-/
namespace ElevenPilot
open Twelve Real

def testRange (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, i => p i
  | k+1, i => testRange p k i && testRange p k (i+2^k)

def each (n : ℕ) (p : ℕ → Bool) :=
  testRange (fun i => decide (n ≤ i) || p i) (n.log2+1) 0

private theorem testRange_sound {p : ℕ → Bool} (k i : ℕ) (h : testRange p k i = true)
    (j : ℕ) (hl : i ≤ j) (hu : j < i+2^k) : p j = true := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero] at hu
    rw [show j=i by omega]
    exact h
  | succ k ih =>
    rw [testRange,Bool.and_eq_true] at h
    rw [pow_succ] at hu
    rcases lt_or_ge j (i+2^k) with he | he
    · exact ih i h.1 hl he
    · exact ih _ h.2 he (by omega)

theorem each_sound {p : ℕ → Bool} {n : ℕ} (h : each n p = true)
    (i : ℕ) (hi : i < n) : p i = true := by
  have hh := testRange_sound _ _ h i (Nat.zero_le _)
    (by rw [zero_add]; exact hi.trans (Nat.lt_log2_self))
  simpa only [decide_eq_false (not_le.mpr hi),Bool.false_or] using hh

structure Panel where
  n : ℕ
  lower : ℕ → ℤ
  row : ℕ → ℕ

namespace Panel
def rev (P : Panel) (i : ℕ) : ℕ := P.n-1-i

theorem rev_lt {P : Panel} {i : ℕ} (hi : i < P.n) : P.rev i < P.n := by unfold rev; omega
theorem rev_rev {P : Panel} {i : ℕ} (hi : i < P.n) : P.rev (P.rev i) = i := by unfold rev; omega

def coherent (P : Panel) : Bool :=
  decide (0 < P.n ∧ P.lower 0 ≤ -115700000) &&
    each (P.n-1) (fun i => decide (P.lower (i+1) ≤ -P.lower (P.rev i)))

def step (P : Panel) (A B : ℕ) : Bool :=
  each P.n fun i => Packed.check P.n A (P.row (P.rev i)) (Packed.read B i)

def reverseCheck (P : Panel) (A B : ℕ) : Bool :=
  each P.n fun i => decide (Packed.read B i ≤ Packed.read A (P.rev i))

def verify (P : Panel) (checkTurn : ℤ → ℤ → ℤ → Bool) : Bool :=
  P.coherent && each P.n fun j => each P.n fun i =>
    checkTurn (P.lower i) (P.lower j) (Packed.read (P.row j) i)

noncomputable section

def level (P : Panel) (i : ℕ) : ℝ := (P.lower i : ℝ)/10^8

def Fits (P : Panel) (t : ℝ) (i : ℕ) : Prop :=
  i < P.n ∧ P.level i ≤ t ∧ P.level (P.rev i) ≤ -t

theorem Fits.flip {P : Panel} {t : ℝ} {i : ℕ} (h : P.Fits t i) :
    P.Fits (-t) (P.rev i) :=
  ⟨rev_lt h.1,h.2.2,by rw [neg_neg,rev_rev h.1]; exact h.2.1⟩

theorem cover {P : Panel} (hv : P.coherent = true) {t : ℝ} (ht : |t| ≤ 1157/1000) :
    ∃ i, P.Fits t i := by
  simp only [coherent,Bool.and_eq_true,decide_eq_true_eq] at hv
  have h₀ : (P.lower 0:ℝ) ≤ -115700000 := by exact_mod_cast hv.1.2
  have hl : P.level 0 ≤ t := by unfold level; linarith only [h₀,(abs_le.mp ht).1]
  have hh := Nat.findGreatest_spec (P:=fun i => P.level i ≤ t) (Nat.zero_le (P.n-1)) hl
  let i := Nat.findGreatest (fun i => P.level i ≤ t) (P.n-1)
  have hi : i ≤ P.n-1 := Nat.findGreatest_le _
  refine ⟨i,by omega,hh,?_⟩
  rcases lt_or_eq_of_le hi with hlt|heq
  · have hnext : t < P.level (i+1) := not_le.mp
      (Nat.findGreatest_is_greatest (Nat.lt_succ_self i) hlt)
    have h := each_sound hv.2 _ hlt
    have he : (P.lower (i+1):ℝ) ≤ -P.lower (P.rev i) := by exact_mod_cast of_decide_eq_true h
    unfold level at hnext ⊢
    linarith only [hnext,he]
  · rw [show P.rev i = 0 by unfold rev; omega]
    unfold level
    linarith only [h₀,(abs_le.mp ht).2]

structure Valid (P : Panel) (R : ℝ) : Prop where
  bins : P.coherent = true
  cost : ∀ i j, i < P.n → j < P.n →
    TurnBound R (P.level i) (P.level j) ((Packed.read (P.row j) i:ℝ)*turnUnit)

theorem verify_sound {P : Panel} {R : ℝ} {checkTurn : ℤ → ℤ → ℤ → Bool}
    (hs : ∀ {a b d : ℤ}, checkTurn a b d = true →
      TurnBound R (a/10^8) (b/10^8) (d*turnUnit)) (h : P.verify checkTurn = true) :
    P.Valid R := by
  rw [verify,Bool.and_eq_true] at h
  exact ⟨h.1,fun i j hi hj => hs (each_sound (each_sound h.2 j hj) i hi)⟩

/-- Profile A supplies a lower bound on the normal angle a in a frame
with angle x. The condition is required in each bin touching t. -/
def Tracks (P : Panel) (A : ℕ) (x a t : ℝ) : Prop :=
  ∀ i, P.Fits t i → x+(Packed.read A i:ℝ)*turnUnit ≤ a

theorem Tracks.progress {P : Panel} {A B : ℕ} {x a b t w R : ℝ} {q : Square}
    (ha : P.Tracks A x a t) (hv : P.Valid R) (hs : P.step A B = true)
    (hq : Normalized q) (oq : ¬Inner q) (hf : q.far ≤ R^2)
    (hi : Incoming q a t) (ho : Outgoing q b w) (ht : |t| ≤ 1157/1000) :
    P.Tracks B x b w := by
  intro j hj
  obtain ⟨i,h⟩ := cover hv.bins ht
  have hturn := TurnBound.apply (hv.cost i _ h.1 (rev_lt hj.1)) hq oq hf hi ho h.2.1 hj.2.2
  have hc := Packed.check_sound (each_sound hs j hj.1) i h.1
  have hle : (Packed.read B j:ℝ) ≤ Packed.read A i + (Packed.read (P.row (P.rev j)) i:ℝ) := by
    exact_mod_cast hc
  linarith only [hturn,ha i h,mul_le_mul_of_nonneg_right hle turnUnit_pos.le]

theorem Tracks.join {P : Panel} {A B C : ℕ} {x y a t : ℝ} {d : ℤ}
    (ha : P.Tracks A x a t) (hb : P.Tracks B (-y) (π-a) (-t))
    (hc : P.coherent = true) (ht : |t| ≤ 1157/1000)
    (hr : P.reverseCheck B C = true)
    (hs : Packed.check P.n A C (d+184320) = true) :
    x+(d:ℝ)*turnUnit ≤ y := by
  obtain ⟨i,h⟩ := cover hc ht
  have hh := Packed.check_sound hs i h.1
  have hn := of_decide_eq_true (each_sound hr i h.1)
  have hle : (d:ℝ)+184320 ≤ Packed.read A i + (Packed.read B (P.rev i):ℝ) := by
    exact_mod_cast hh.trans (add_le_add le_rfl hn)
  have hπ : 184320*turnUnit = π := by unfold turnUnit; ring
  linarith only [ha i h,hb _ h.flip,mul_le_mul_of_nonneg_right hle turnUnit_pos.le,hπ]

end
end Panel
end ElevenPilot
