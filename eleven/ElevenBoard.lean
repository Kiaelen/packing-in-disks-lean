module
public import ElevenTransitions
public import ElevenFourCases

@[expose] public section

/-! ## Four vertices and twelve directed tables -/
namespace ElevenPilot.Path
open Twelve Twelve.Three ElevenOuter Real LaneTest
noncomputable section

structure Board where
  a : Domain
  b : Domain
  c : Domain
  d : Domain
  ab : Matrix
  ac : Matrix
  ad : Matrix
  ba : Matrix
  bc : Matrix
  bd : Matrix
  ca : Matrix
  cb : Matrix
  cd : Matrix
  da : Matrix
  db : Matrix
  dc : Matrix

structure Witness (q t u v : Square) (R : Board) (i j k l : ℕ) : Prop where
  a : Selected q R.a i
  b : Selected t R.b j
  c : Selected u R.c k
  d : Selected v R.d l
  ab : Holds (R.ab i) j (angle t-angle q)
  ac : Holds (R.ac i) k (angle u-angle q)
  ad : Holds (R.ad i) l (angle v-angle q)
  ba : Holds (R.ba j) i (angle q-angle t)
  bc : Holds (R.bc j) k (angle u-angle t)
  bd : Holds (R.bd j) l (angle v-angle t)
  ca : Holds (R.ca k) i (angle q-angle u)
  cb : Holds (R.cb k) j (angle t-angle u)
  cd : Holds (R.cd k) l (angle v-angle u)
  da : Holds (R.da l) i (angle q-angle v)
  db : Holds (R.db l) j (angle t-angle v)
  dc : Holds (R.dc l) k (angle u-angle v)

def Present (q t u v : Square) (R : Board) := ∃ i j k l, Witness q t u v R i j k l

def blank : Matrix := fun _ => ⟨0,0⟩
def starting (D : Domain) : Board :=
  ⟨D,D,D,D,blank,blank,blank,blank,blank,blank,blank,blank,blank,blank,blank,blank⟩

theorem initialLabel {D : Domain} (k : Known D)
    (h : (decide (0 < D.size) && narrowCell true innerRoot (box (D.key 0)))=true)
    {q : Square} (hn : Normalized q) (hi : Inner q) : Selected q D 0 := by
  rw [Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1,k _ h.1 hn hi (narrow_sound (k:=true) hn hi (inner_root hn hi) h.2)⟩

theorem blank_holds {q t : Square} {m : ℕ} (h : Both q t m) :
    Holds (blank 0) 0 (angle t-angle q) ∧ Holds (blank 0) 0 (angle q-angle t) := by
  have e := h.forward.ordered
  have f := h.backward.ordered
  rw [jump_direction] at f
  unfold direction at e f
  push_cast at f
  obtain ⟨a,b⟩ := beta_limit h.forward.left
  obtain ⟨c,d⟩ := beta_limit h.forward.right
  have lo := angle_of_bound (q:=q) (t:=t) (k:=-2880) (by rw [minus_quarter];linarith)
  have hi := angle_of_bound (q:=t) (t:=q) (k:=-14400) (by unfold degrees unit;push_cast;linarith)
  norm_num [Holds,blank,atLane] at lo hi ⊢
  constructor <;> constructor <;> linarith only [lo,hi]

def finalTest (A : Matrix) (m n : ℕ) : Bool :=
  sweep (fun i => emptyRow (A i) n) 0 m

theorem finished {A : Matrix} {m n i j : ℕ} {x : ℝ}
    (f : finalTest A m n=true) (hi : i<m) (hj : j<n) (h : Holds (A i) j x) : False := by
  have z := sweep_sound (f:=fun i => emptyRow (A i) n) (i:=i) f (Nat.zero_le _) (by simpa using hi)
  exact emptyRow_false hj h z

end
end ElevenPilot.Path
