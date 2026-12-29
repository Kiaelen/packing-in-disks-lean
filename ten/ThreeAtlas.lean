module

public import ThreePair

@[expose] public section

namespace Twelve.Three
open Real

/-- Packed center bounds and a pair of angular cuts, in units of π/5760.
    Angles are biased by 1440 units to represent negative values. -/
def body (r : ℕ) : Cell :=
  ⟨.ofNat (r &&& 131071), .ofNat ((r >>> 17) &&& 131071),
   .ofNat ((r >>> 34) &&& 131071), .ofNat ((r >>> 51) &&& 131071)⟩

def lowerCut (r : ℕ) : ℤ := .ofNat ((r >>> 68) &&& 8191) - (1440:ℤ)
def upperCut (r : ℕ) : ℤ := .ofNat ((r >>> 81) &&& 8191) - (1440:ℤ)

def src (e : ℕ) : ℕ := e &&& 4095
def dst (e : ℕ) : ℕ := (e >>> 12) &&& 4095
def gap (e : ℕ) : ℕ := (e >>> 24) &&& 16383

def goodEdge (R : ℕ → ℕ) (e : ℕ) : Bool :=
  clearEdge (body (R (src e))) (body (R (dst e))) (gap e)

def edgeBlock (R E : ℕ → ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | i, n+1 => goodEdge R (E i) && edgeBlock R E (i+1) n

theorem edgeBlock_sound {R E : ℕ → ℕ} {i n : ℕ}
    (h : edgeBlock R E i n = true) : ∀ j, i ≤ j → j < i+n → goodEdge R (E j) = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    simp only [edgeBlock,Bool.and_eq_true] at h
    intro j h₁ h₂
    rcases h₁.eq_or_lt with he|he
    · exact he ▸ h.1
    exact ih h.2 j he (by omega)
