module
public import ThreeHeight
public import ThreeBound
@[expose] public section

/-!
# Certified angular exclusions on one sector

The payload carries twelve-bit right endpoints in increasing order.
Each slab compares a lower bound for the supporting height with
an upper bound compatible with the endpoints of an outer marker.
-/
namespace Twelve.Three
open Real
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

def sepDist (L U k : ℤ) (l u : ℕ) : ℕ :=
  (max (L-k-u) (k+l-U)).toNat

theorem sepDist_le {L U k : ℤ} {l u : ℕ} {t z : ℝ}
    (ht : (l:ℝ)*unit ≤ t ∧ t ≤ u*unit) (hz : (L:ℝ)*unit < z ∧ z < U*unit) :
    (sepDist L U k l u : ℝ)*unit ≤ |z-(k*unit+t)| := by
  unfold sepDist
  by_cases h : max (L-k-u) (k+l-U) ≤ 0
  · rw [Int.toNat_eq_zero.mpr h,Nat.cast_zero,zero_mul]
    exact abs_nonneg _
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (le_of_not_ge h)]
  rcases le_total (k+l-U) (L-k-u) with h|h
  · rw [max_eq_left h]
    push_cast
    linarith only [ht.2,hz.1,le_abs_self (z-(k*unit+t))]
  · rw [max_eq_right h]
    push_cast
    linarith only [ht.1,hz.2,neg_le_abs (z-(k*unit+t))]

def slabs (w : Cell) (L U k : ℤ) (stop : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n+1, l, code =>
      if l = stop then true else
      let u := code &&& 4095
      decide (u ≤ stop) &&
        beyond (lowHeight w l u) (sepDist L U k l u) &&
        slabs w L U k stop n u (code >>> 12)

def Limited (h δ : ℝ) : Prop :=
  δ ≤ π/2 ∧ ∀ e : ℝ, 0 ≤ e → e ≤ δ → Below h e

theorem slabs_false {w : Cell} {L U k : ℤ} {stop n l code : ℕ} {q : Square} {t z : ℝ}
    (hw : slabs w L U k stop n l code = true) (hq : Fits w q)
    (hstop : stop ≤ 2880)
    (ht : (l:ℝ)*unit ≤ t ∧ t < stop*unit)
    (hz : (L:ℝ)*unit < z ∧ z < U*unit)
    (hb : Limited (Height q t) |z-(k*unit+t)|) : False := by
  induction n generalizing l code with
  | zero => simp only [slabs,Bool.false_eq_true] at hw
  | succ n ih =>
    rw [slabs] at hw
    split at hw
    · next he => subst l; exact (not_lt.mpr ht.1) ht.2
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hw
    rcases le_total t (((code &&& 4095 : ℕ) : ℝ)*unit) with h|h
    · have hu := hw.1.1.trans hstop
      have e := And.intro ht.1 h
      exact beyond_false (lowHeight_le hq e hu) (sepDist_le e hz) hb.1 hb.2 hw.1.2
    · exact ih hw.2 ⟨h,ht.2⟩

def Cell.clock (w : Cell) : Cell := ⟨w.b,-w.c,w.d,-w.a⟩

def clock (q : Square) : Square := ⟨q.b,-q.a,q.θ+π/2⟩

theorem Fits.clock {w : Cell} {q : Square} (h : Fits w q) : Fits w.clock (Three.clock q) := by
  simp only [Fits,Cell.clock,Three.clock,Int.cast_neg,mul_neg,neg_le_neg_iff]
  exact ⟨h.2.1,h.2.2.1,h.2.2.2,h.1⟩

theorem he_turn (q : Square) (t : ℝ) :
    Height (turn q) t = Height q (t-π/2) := by
  simp [Height,turn,cos_sub,sin_sub]
  ring

theorem he_clock (q : Square) (t : ℝ) :
    Height (clock q) t = Height q (t+π/2) := by
  simp [Height,clock,cos_add,sin_add]
  ring
