module
public import ClearingShutter
@[expose] public section

/-! ## Universal restrictions on the third inner square -/
namespace ElevenPilot.Clearing.Ring
open Real Twelve Short
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

structure Band where
  clip : Bin
  lower : ℤ
  upper : ℤ

def Band.Holds (g : Band) (F : Sites) : Prop :=
  g.clip.Contains (F 7) (origin F) ∧ g.lower ≤ localY (F 7)+rot (F 7) (origin F) ∧
    localY (F 7)+rot (F 7) (origin F) ≤ g.upper

def Band.permits (g : Band) (b : Bin) : Bool :=
  Fast.covers g.clip b && decide (g.lower ≤ b.y+b.t ∧ b.Y+b.T ≤ g.upper)

def trim (b : Bin) := (facets 7).foldl Fast.slice b

inductive Sweep where
  | check (i : Index) (f : Film)
  | fork (d : ℕ) (l r : Sweep)
  | keep

def Sweep.valid (g : Band) (W : ℤ) : Sweep → Bin → Bool
  | .keep, b => voided (trim b) || g.permits (trim b)
  | .check i f, b => admissible i && f.accepts i (trim b) (start W i)
  | .fork j l r, b =>
    let w := halves b j
    l.valid g W w.1 && r.valid g W w.2

variable {F : Sites} {u : Bin} {W : ℤ} {g : Band}

def Claim (g : Band) (W : ℤ) (u : Bin) : Prop :=
  ∀ {F : Sites}, Outside F → -(W:ℝ) ≤ localY (F 0) →
    u.Contains (F 7) (origin F) → g.Holds F

theorem divide (i : ℕ) (a : Claim g W (halves u i).1)
    (b : Claim g W (halves u i).2) : Claim g W u := by
  intro F h w p
  exact (halves_ok p i).elim (a h w) (b h w)

theorem Sweep.sound (f : Sweep) (ok : f.valid g W u=true) : Claim g W u := by
  induction f generalizing u with
  | keep =>
    intro F h w p
    have m := Fast.facets_ok p (h.ground 7).rays
    change (trim u).Contains (F 7) (origin F) at m
    rw [Sweep.valid,Bool.or_eq_true] at ok
    have t := ok.resolve_left (live m)
    rw [Band.permits,Bool.and_eq_true,decide_eq_true_eq] at t
    have l := Int.cast_le (R:=ℝ) |>.mpr t.2.1
    have r := Int.cast_le (R:=ℝ) |>.mpr t.2.2
    push_cast at l r
    exact ⟨Fast.covers_ok m t.1,l.trans (add_le_add m.y m.t),(add_le_add m.Y m.T).trans r⟩
  | check i f =>
    intro F h w p
    rw [Sweep.valid,Bool.and_eq_true] at ok
    exact (Film.no h (connects_ok h ok.1) (Fast.facets_ok p (h.ground 7).rays)
      (start_ok h w i) ok.2).elim
  | fork d a b l r =>
    simp only [Sweep.valid,Bool.and_eq_true] at ok
    exact divide d (l ok.1) (r ok.2)

def empty : Band := ⟨⟨0,0,0,0,0,0⟩,0,0⟩

theorem impossible (h : Outside F) (ok : Claim empty W (foundation 7)) :
    localY (F 0) < -(W:ℝ) := by
  by_contra! t
  have p := (ok h t (h.location 7)).1.X
  norm_num [empty] at p
  exact not_le.mpr (h.ground 7).positive p

theorem common (h : Outside F) (ok : Claim g 658000 (foundation 7)) : g.Holds F := by
  refine ok h ?_ (h.location 7)
  simpa [foundation] using (h.location 0).y

end
end ElevenPilot.Clearing.Ring
