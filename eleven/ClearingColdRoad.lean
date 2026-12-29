module
public import ClearingFocusArm
@[expose] public section

/-! ## Subdividing a long list of pairwise checks without changing its statement -/
namespace ElevenPilot.Clearing.ColdRoad
open Arm
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

variable {α β : Type} {p : α → β → Bool} {u : List α} {v : List β}
  {i m n k : ℕ} {r : Road} {B : Domain}

def piece (p : α → β → Bool) (u : List α) (v : List β) (i : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => (match u[i]?,v[i]? with
      | some a,some b => p a b
      | _,_ => false) && piece p u v (i+1) n

theorem join (a : piece p u v i m=true) (b : piece p u v (i+m) n=true) :
    piece p u v i (m+n)=true := by
  induction m generalizing i with
  | zero => simpa using b
  | succ m ih =>
    rw [piece,Bool.and_eq_true] at a
    rw [Nat.succ_add,piece,Bool.and_eq_true]
    exact ⟨a.1,ih a.2 (by rwa [show i+1+m=i+(m+1) by omega])⟩

private theorem tail_piece {a : α} {b : β} :
    piece p (a::u) (b::v) (i+1) n = piece p u v i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [piece,piece]
    simp only [List.getElem?_cons_succ,ih]

theorem grouped (k : u.length = n) (h : piece p u v 0 n=true) : across p u v=true := by
  subst n
  induction u generalizing v with
  | nil => rfl

-- The table of transfers may not omit any of the first strips.
  | cons a u ih =>
    cases v with
    | nil => simp [piece] at h
    | cons b v =>
      simp only [List.length_cons,piece,List.getElem?_cons_zero,Bool.and_eq_true,tail_piece] at h
      rw [across,Bool.and_eq_true]
      exact ⟨h.1,ih h.2⟩

def warm (r : Road) (B : Domain) (i j k l : Index) (d : ℤ) :=
  r.first.test i (shrink i (B i)) &&
  checkStops j (shrink j (B j)) r.one &&
  checkStops k (shrink k (B k)) r.two &&
  r.last.test l (shrink l (B l)) &&
  across (test d r.first) r.one r.enter

def slice (r : Road) := piece (fun a => across (test 38336 a) r.two) r.one r.cross

theorem combine (a : slice r i m=true) (b : slice r (i+m) n=true) :
    slice r i (m+n)=true := join a b

theorem enter {i j k l : Index} {d : ℤ}
    (a : warm r B i j k l d=true) (b : slice r 0 n=true) (c : r.one.length=n) :
    r.opened B i j k l d=true := by
  rw [Road.opened,Bool.and_eq_true]
  exact ⟨a,grouped c b⟩

end
end ElevenPilot.Clearing.ColdRoad
