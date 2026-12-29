module
public import ElevenTable

@[expose] public section

/-!
# Sparse certification of path consistency

A transition lists only columns that may change. Every changed lane
must actually be visited. For the selected column the test covers
all labels of the intermediate vertex in parallel.
-/
namespace ElevenPilot.Path
open LaneTest
noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

def diff (r s : Row) : ℕ := (r.lo ^^^ s.lo) ||| (r.neg ^^^ s.neg)

def clear (d j : ℕ) : ℕ := d ^^^ (d &&& (1048575 <<< (20*j)))

lemma clear_other {i j : ℕ} (h : i≠j) (d : ℕ) : atLane (clear d j) i = atLane d i := by
  apply Nat.eq_of_testBit_eq
  intro k
  have small : (1048575:ℕ).testBit k = decide (k<20) := Nat.testBit_two_pow_sub_one 20 k
  simp only [atLane,clear,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,Nat.testBit_and,
    Nat.testBit_xor,small]
  by_cases hk : k<20
  · have hole : (decide (20*i+k ≥ 20*j) && (1048575:ℕ).testBit (20*i+k-20*j))=false := by
      rw [show (1048575:ℕ).testBit (20*i+k-20*j) = decide (20*i+k-20*j < 20) from
        Nat.testBit_two_pow_sub_one 20 _]
      rcases lt_or_gt_of_ne h with a|a
      · rw [decide_eq_false (by omega : ¬20*i+k≥20*j)]
        rfl
      · rw [decide_eq_false (by omega : ¬20*i+k-20*j < 20)]
        simp
    rw [hole]
    simp
  · simp [hk]

lemma diff_eq {r s : Row} {i : ℕ} (h : atLane (diff r s) i = 0) :
    atLane r.lo i = atLane s.lo i ∧ atLane r.neg i = atLane s.neg i := by
  have hb (k : ℕ) : (atLane (diff r s) i).testBit k = false := by rw [h]; simp
  have pair (k : ℕ) : (atLane r.lo i).testBit k = (atLane s.lo i).testBit k ∧
      (atLane r.neg i).testBit k = (atLane s.neg i).testBit k := by
    specialize hb k
    simp only [atLane,diff,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_or,
      Nat.testBit_xor] at hb ⊢
    cases e : (1048575:ℕ).testBit k
    · simp
    · rw [e,Bool.and_true,Bool.or_eq_false_iff] at hb
      simp only [Bool.and_true]
      constructor
      · exact by_contra fun hn => (show true ≠ false by decide) ((Bool.xor_iff_ne.mpr hn).symm.trans hb.1)
      · exact by_contra fun hn => (show true ≠ false by decide) ((Bool.xor_iff_ne.mpr hn).symm.trans hb.2)
  exact ⟨Nat.eq_of_testBit_eq (fun k => (pair k).1),Nat.eq_of_testBit_eq (fun k => (pair k).2)⟩

def runEdits (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, d, _ => decide (d=0)
  | n+1, d, p => let j := p &&& 2047; f j && runEdits f n (clear d j) (p >>> 11)

def editRow (f : ℕ → Bool) (r s : Row) (p : ℕ) :=
  runEdits f (p &&& 2047) (diff r s) (p >>> 11)

theorem runEdits_sound {f : ℕ → Bool} {n d p : ℕ} (h : runEdits f n d p = true) (i : ℕ) :
    f i=true ∨ atLane d i=0 := by
  induction n generalizing d p with
  | zero =>
    rw [runEdits,decide_eq_true_eq] at h
    right
    simp [atLane,h]
  | succ n ih =>
    simp only [runEdits,Bool.and_eq_true] at h
    by_cases he : i=p &&& 2047
    · exact .inl (he.symm ▸ h.1)
    have e := ih h.2
    rw [clear_other he] at e
    exact e

theorem editRow_sound {f : ℕ → Bool} {r s : Row} {p i : ℕ} {x : ℝ}
    (h : editRow f r s p = true) (hr : Holds r i x)
    (hs : f i=true → Holds s i x) : Holds s i x := by
  rcases runEdits_sound h i with e|e
  · exact hs e
  obtain ⟨a,b⟩ := diff_eq e
  rw [Holds,←a,←b]
  exact hr

def liftRow (a : Row) (B : Matrix) (r s : Row) (n p : ℕ) : Bool :=
  editRow (fun j => triangle a (B j) r s j n) r s p

theorem liftRow_sound {a : Row} {B : Matrix} {r s : Row} {i k n p : ℕ} {x y : ℝ}
    (hk : k<n) (ha : Holds a k x) (hb : Holds (B i) k y) (hr : Holds r i (x-y))
    (h : liftRow a B r s n p=true) : Holds s i (x-y) :=
  editRow_sound h hr (fun he => triangle_sound hk ha hb hr he)

end
end ElevenPilot.Path
