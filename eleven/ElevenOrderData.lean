module

public import ElevenEndpoints
public import ElevenArc

@[expose] public section

/-! ## Ordered gaps in a lifted turn of an eleven-square packing -/
namespace ElevenPilot
open Twelve Real
noncomputable section

def NoSeven : Prop :=
  ∀ {q t a b : Square}, Normalized q → Normalized t → Normalized a → Normalized b →
    Inner q → Inner t → ¬Inner a → ¬Inner b →
    (∀ z, q.inside z → ¬t.inside z) →
    (∀ z, t.inside z → ¬a.inside z) →
    (∀ z, q.inside z → ¬b.inside z) →
    direction q ≤ direction t → direction t ≤ direction a → direction b ≤ direction q →
    startpoint b + 2*π < endpoint a + 5*(40730*π/(1024*180))

def jump (q : Square) (k : ℤ) : Square := {q with θ := q.θ + k*(2*π)}

/-- Ordered outer witnesses between two consecutive inner centers.
The lifted angles are ordinary real numbers. Both end squares and
all witnesses are pairwise separated in the plane. -/
structure Gap (q t : Square) (m : ℕ) : Prop where
  left : Normalized q
  right : Normalized t
  innerLeft : Inner q
  innerRight : Inner t
  separated : ∀ z, q.inside z → ¬t.inside z
  ordered : direction q ≤ direction t
  outer : ∃ O : Fin m → Square,
    (∀ i, Normalized (O i)) ∧ (∀ i, ¬Inner (O i)) ∧
    (∀ i z, q.inside z → ¬(O i).inside z) ∧
    (∀ i z, t.inside z → ¬(O i).inside z) ∧
    (∀ i j, i ≠ j → ∀ z, (O i).inside z → ¬(O j).inside z) ∧
    (∀ i, direction q ≤ direction (O i)) ∧
    (∀ i, direction (O i) ≤ direction t) ∧ Monotone (fun i => direction (O i))

def ThreeCycle (q t u : Square) (a b c : ℕ) : Prop :=
  Gap q t a ∧ Gap t u b ∧ Gap u (jump q 1) c

def FourCycle (q t u v : Square) (a b c d : ℕ) : Prop :=
  Gap q t a ∧ Gap t u b ∧ Gap u v c ∧ Gap v (jump q 1) d

theorem jump_direction (q : Square) (k : ℤ) : direction (jump q k) = direction q + k*(2*π) := by
  unfold jump direction
  dsimp
  ring

theorem jump_startpoint (q : Square) (k : ℤ) : startpoint (jump q k) = startpoint q + k*(2*π) := by
  unfold jump startpoint
  dsimp
  ring

theorem jump_endpoint (q : Square) (k : ℤ) : endpoint (jump q k) = endpoint q + k*(2*π) := by
  unfold jump endpoint
  dsimp
  ring

theorem jump_inside (q : Square) (k : ℤ) (z : Point) : (jump q k).inside z ↔ q.inside z := by
  simp only [Square.inside,jump,frame,cos_add_int_mul_two_pi,sin_add_int_mul_two_pi]

theorem Normalized.jump {q : Square} (h : Normalized q) (k : ℤ) : Normalized (ElevenPilot.jump q k) :=
  ⟨h.large,h.folded,h.central,h.wall⟩

theorem jump_inner (q : Square) (k : ℤ) : Inner (jump q k) ↔ Inner q := Iff.rfl

end
end ElevenPilot
