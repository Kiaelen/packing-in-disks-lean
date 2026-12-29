module
public import ThreeWindow
public import ThreeBlock
@[expose] public section

namespace Twelve.Three

def cutOK (j : ℕ) := ∃ code : ℕ, testCut (rows j) code = true

def cutBlock : ℕ → ℕ → ℕ → Bool
  | _,0,_ => true
  | i,n+1,code =>
      testCut (rows i) (code >>> 8) &&
      cutBlock (i+1) n (code >>> (40 + 12*(code &&& 255)))

theorem cutSpan (i n code : ℕ) (h : cutBlock i n code = true) :
    Span cutOK i (i+n) := by
  induction n generalizing i code with
  | zero => unfold Span;omega
  | succ n ih =>
    simp only [cutBlock,Bool.and_eq_true] at h
    intro j h₁ h₂
    rcases h₁.eq_or_lt with he|he
    · exact he ▸ (show cutOK i from ⟨_,h.1⟩)
    exact ih _ _ h.2 j he (by omega)
