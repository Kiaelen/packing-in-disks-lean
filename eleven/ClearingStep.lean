module
public import ClearingMix
@[expose] public section

/-! ## One simultaneous contraction

All dual calculations in a batch are valid on the incoming box.
Therefore the coordinate contractions may be intersected in any order.
The last option is a strict contradiction with the input. -/
namespace ElevenPilot.Clearing
open Real Twelve Short
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

inductive Side
  | x | y | t | X | Y | T | void

def Side.weight : Side → Weight
  | .x => ⟨1,0,0⟩
  | .y => ⟨0,1,0⟩
  | .t => ⟨0,0,1⟩
  | .X => ⟨-1,0,0⟩
  | .Y => ⟨0,-1,0⟩
  | .T => ⟨0,0,-1⟩
  | .void => .zero

def Side.bound (s : Side) (m : ℤ) (i : Index) :=
  Row.item i s.weight m

def Side.tighten (s : Side) (m : ℤ) (a : Bin) : Bin :=
  match s with
  | .x => {a with x := max a.x (-m)}
  | .y => {a with y := max a.y (-m)}
  | .t => {a with t := max a.t (-m)}
  | .X => {a with X := min a.X m}
  | .Y => {a with Y := min a.Y m}
  | .T => {a with T := min a.T m}
  | .void => if m<0 then {a with x := a.X+1} else a

theorem Side.tighten_sound (s : Side) {q : Square} {z : ℝ} {m : ℤ} {a : Bin}
    (h : a.Contains q z) (e : 0 ≤ (m:ℝ)+s.weight.value q z) :
    (s.tighten m a).Contains q z := by
  cases s
  case void =>
    simp [weight] at e
    have e' : 0 ≤ m := by exact_mod_cast e
    simpa only [tighten,ite_eq_right (not_lt.mpr e')] using h
  all_goals
    simp [weight,Weight.value] at e
    constructor <;> simp only [tighten,Int.cast_max,Int.cast_min,Int.cast_neg,
      max_le_iff,le_min_iff] <;>
    first | exact h.x | exact h.y | exact h.t | exact h.X | exact h.Y | exact h.T |
      (constructor <;> linarith only [e,h.x,h.y,h.t,h.X,h.Y,h.T])

structure Move where
  atSite : Index
  side : Side
  m : ℤ
  amount : ℕ
  certificate : Dual

def Move.goal (s : Move) := s.side.bound s.m s.atSite

def Move.check (w : Move) (P : Atlas) (A : Discounts) : Bool :=
  w.certificate.check A P && decide (0<w.amount ∧
    ((w.certificate.row A).plus (w.goal.times (-(w.amount:ℤ)))).maxAt P ≤ 0)

def Move.apply (w : Move) (B : Domain) : Domain :=
  fun i => if i=w.atSite then w.side.tighten w.m (B i) else B i

variable {F : Sites} {B : Domain} {P : Atlas} {A : Discounts}

theorem Move.sound (h : Input F) (p : Covered P F) {w : Move}
    (ok : w.check P A=true) (r : Located B F) : Located (w.apply B) F := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  have e := (Dual.sound h p ok.1).reduce p ok.2.1 ok.2.2
  rw [goal,Side.bound,Row.Holds,Row.item_value] at e
  intro i
  unfold apply
  split
  · next h => subst i; exact w.side.tighten_sound (r w.atSite) e
  exact r i

def applyAll (B : Domain) : List Move → Domain
  | [] => B
  | w::l => applyAll (w.apply B) l

theorem applyAll_sound (h : Input F) (p : Covered P F) (l : List Move)
    (ok : l.all (fun w => w.check P A)=true) (r : Located B F) :
    Located (applyAll B l) F := by
  induction l generalizing B with
  | nil => exact r
  | cons w l ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact ih ok.2 (Move.sound h p ok.1 r)

end
end ElevenPilot.Clearing
