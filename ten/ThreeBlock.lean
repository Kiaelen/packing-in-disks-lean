module
public import ThreeTables
@[expose] public section

namespace Twelve.Three

def Span (P : ℕ → Prop) (i n : ℕ) := ∀ j, i ≤ j → j < n → P j

theorem combine {P : ℕ → Prop} {i k n : ℕ}
    (h : Span P i k) (h' : Span P k n) : Span P i n := by
  intro j hi hn
  rcases lt_or_ge j k with hlt|hge
  · exact h j hi hlt
  exact h' j hge hn

def edgeOK (i : ℕ) := goodEdge rows (edgeRows i) = true

theorem edgeSpan (i n : ℕ) (h : edgeBlock rows edgeRows i n = true) :
    Span edgeOK i (i+n) := edgeBlock_sound h
