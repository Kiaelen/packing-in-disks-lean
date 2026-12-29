module
public import DiskGeometry
@[expose] public section

namespace Twelve.Three

/-- Normalize by rotations only. In a two-way tie the equal minima
occupy the first and second positions. -/
theorem cyc3 {P : ℕ → ℕ → ℕ → Prop} (hc : ∀ a b c, P a b c → P b c a)
    (h : ∃ a b c, a+b+c=7 ∧ P a b c) :
    ∃ a b c, a+b+c=7 ∧ a ≤ b ∧ a ≤ c ∧ (a = c → a = b) ∧ P a b c := by
  obtain ⟨a,b,c,h₇,hp⟩ := h
  have hh : (a ≤ b ∧ a < c) ∨ (b ≤ c ∧ b < a) ∨ (c ≤ a ∧ c < b) := by omega
  rcases hh with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact ⟨a,b,c,h₇,h₁,h₂.le,fun e => (h₂.ne e).elim,hp⟩
  · exact ⟨b,c,a,by omega,h₁,h₂.le,fun e => (h₂.ne e).elim,hc _ _ _ hp⟩
  · exact ⟨c,a,b,by omega,h₁,h₂.le,fun e => (h₂.ne e).elim,hc _ _ _ (hc _ _ _ hp)⟩

end Twelve.Three
