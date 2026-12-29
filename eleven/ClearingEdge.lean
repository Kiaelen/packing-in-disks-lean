module
public import ClearingAffine
@[expose] public section

/-! ## Angular cuts as ordinary integer rows -/
namespace ElevenPilot.Clearing
open Real Twelve Short
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

abbrev Edge := Fin 9

def source : Edge → Index := ![0,1,2,3,4,5,0,3,7]
def target : Edge → Index := ![1,2,3,4,5,6,7,7,4]
def gapAt : Edge → ℤ := ![0,38336,38336,38336,38336,38336,0,0,0]

theorem Outside.edge {F : Sites} (h : Outside F) (i : Edge) :
    Link (F (source i)) (F (target i)) (gapAt i) := by
  fin_cases i
  · exact h.t2
  · exact h.o23
  · exact h.o34
  · exact h.o45
  · exact h.o56
  · exact h.o67
  · exact h.tu
  · exact h.o4u
  · exact h.uo5

structure Ticket where
  edge : Edge
  m : ℤ
  x : ℤ
  y : ℤ
  u : ℤ
  v : ℤ
  t : ℤ
  a : ℤ
  b : ℤ
  word : ℕ

def Ticket.row (w : Ticket) : Row :=
  .pair (source w.edge) (target w.edge) ⟨-w.x,-w.y,w.t⟩ ⟨-w.u,-w.v,-w.t⟩ (w.m*1000000)

def Ticket.accept (w : Ticket) (P : Atlas) : Bool :=
  let i := P (source w.edge)
  let j := P (target w.edge)
  i.interval j (gapAt w.edge) w.a w.b &&
    (decide (w.b ≤ w.a) ||
    Clearing.pass ⟨i.shape,⟨0,w.x,w.y⟩⟩ ⟨j.shape,⟨0,w.u,w.v⟩⟩
      (-w.m) (-w.t) w.a w.b w.word)

variable {F : Sites} {P : Atlas}

theorem Ticket.sound (w : Ticket) (h : Outside F) (p : Covered P F)
    (c : w.accept P=true) : w.row.Holds F := by
  simp only [accept,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at c
  have g := h.edge w.edge
  have u := p (source w.edge)
  have v := p (target w.edge)
  obtain ⟨a,b⟩ := Panel.interval_sound u v g c.1
  rcases c.2 with e|ok
  · exact (not_lt.mpr ((degrees_mono e).trans a) b).elim
  have e := Clearing.pass_sound (P:=⟨_,⟨0,w.x,w.y⟩⟩) (Q:=⟨_,⟨0,w.u,w.v⟩⟩)
    u.points v.points v.size u.size g.sep a b ok
  rw [Row.Holds,row,Row.pair_value]
  simp only [Weight.value,Price.rate,Price.plane,rot] at e ⊢
  push_cast at e ⊢
  linarith only [e]

def takeSigned (u : ℕ) (p : ℕ) : ℤ := ((u >>> p &&& 4294967295:ℕ):ℤ) - 2147483648
def takeAngle (u : ℕ) (p : ℕ) : ℤ := ((u >>> p &&& 65535:ℕ):ℤ) - 32768

def ticket (u : ℕ) : Ticket :=
  ⟨⟨(u &&& 15)%9, Nat.mod_lt _ (by decide)⟩, takeSigned u 4,takeSigned u 36,takeSigned u 68,
    takeSigned u 100,takeSigned u 132,takeSigned u 164,takeAngle u 196,takeAngle u 212,u >>> 228⟩

def bids : List ℕ → Row
  | [] => .zero
  | v::t => (ticket v).row.plus (bids t)

theorem bids_sound (h : Outside F) (p : Covered P F) (L : List ℕ)
    (c : L.all (fun v => (ticket v).accept P) = true) : (bids L).Holds F := by
  induction L with
  | nil => simp only [bids,Row.Holds,Row.zero_value,le_refl]
  | cons v t ih =>
    rw [List.all_cons,Bool.and_eq_true] at c
    exact ((ticket v).sound h p c.1).plus (ih c.2)

end
end ElevenPilot.Clearing
