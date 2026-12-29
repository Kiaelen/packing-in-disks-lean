module
public import ClearingMeet
@[expose] public section

/-! ## One-dimensional searches over T, the fourth and fifth outer slots

The common angular strips control the remaining coordinate of each
slice. A certificate contains only binary partitions and optional
lower bounds on the two polar offsets. -/
namespace ElevenPilot.Clearing.Ring
open Real Twelve Short
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def voided (b : Bin) : Bool := decide (b.X < b.x ∨ b.Y < b.y ∨ b.T < b.t)

theorem live {b : Bin} {q : Square} {z : ℝ} (p : b.Contains q z) :
    voided b ≠ true := by
  intro h
  rcases of_decide_eq_true h with e|e|e
  · exact not_lt_of_ge (p.x.trans p.X) (Int.cast_lt.mpr e)
  · exact not_lt_of_ge (p.y.trans p.Y) (Int.cast_lt.mpr e)
  exact not_lt_of_ge (p.t.trans p.T) (Int.cast_lt.mpr e)

def halves (b : Bin) (i : ℕ) : Bin × Bin :=
  if i=0 then
    let m := (b.x+b.X)/2
    ({b with X:=m},{b with x:=m})
  else if i=1 then
    let m := (b.y+b.Y)/2
    ({b with Y:=m},{b with y:=m})
  else
    let m := (b.t+b.T)/2
    ({b with T:=m},{b with t:=m})

theorem halves_ok {b : Bin} {q : Square} {z : ℝ} (p : b.Contains q z) (i : ℕ) :
    (halves b i).1.Contains q z ∨ (halves b i).2.Contains q z := by
  unfold halves
  split
  · rcases le_total (localX q) (((b.x+b.X)/2:ℤ):ℝ) with l|r
    · exact Or.inl ⟨p.x,p.y,p.t,l,p.Y,p.T⟩
    exact Or.inr ⟨r,p.y,p.t,p.X,p.Y,p.T⟩
  split
  · rcases le_total (localY q) (((b.y+b.Y)/2:ℤ):ℝ) with l|r
    · exact Or.inl ⟨p.x,p.y,p.t,p.X,l,p.T⟩
    exact Or.inr ⟨p.x,r,p.t,p.X,p.Y,p.T⟩
  rcases le_total (rot q z) (((b.t+b.T)/2:ℤ):ℝ) with l|r
  · exact Or.inl ⟨p.x,p.y,p.t,p.X,p.Y,l⟩
  exact Or.inr ⟨p.x,p.y,r,p.X,p.Y,p.T⟩

inductive Film where
  | hit (j k : ℤ)
  | cut (a b : Film)

def axis (i : Index) : ℕ := if i=0 then 0 else 1

def Film.accepts (i : Index) (u : Bin) : Film → Bin → Bool
  | .hit j k, b =>
    let c := Fast.contract i b
    voided c || if i=4 then collides u c j k else collides c u j k
  | .cut l r, b =>
    let w := halves b (axis i)
    l.accepts i u w.1 && r.accepts i u w.2

def connects (i : Index) (F : Sites) : Prop :=
  if i=4 then Link (F 7) (F i) 0 else Link (F i) (F 7) 0

variable {F : Sites} {i : Index} {u b : Bin}

theorem Film.no (h : Outside F) (hc : connects i F) (hu : u.Contains (F 7) (origin F))
    {f : Film} (p : b.Contains (F i) (origin F)) (ok : f.accepts i u b=true) : False := by
  induction f generalizing b with
  | hit j k =>
    have t := Fast.contract_ok h i p
    simp only [Film.accepts,Bool.or_eq_true] at ok
    have m := ok.resolve_left (live t)
    unfold connects at hc
    by_cases e : i=4
    · rw [ite_eq_left e] at hc m
      exact collides_ok hu t hc m
    rw [ite_eq_right e] at hc m
    exact collides_ok t hu hc m
  | cut l r hl hr =>
    simp only [Film.accepts,Bool.and_eq_true] at ok
    exact (halves_ok p (axis i)).elim (fun g => hl g ok.1) (fun g => hr g ok.2)

def start (W : ℤ) (i : Index) : Bin :=
  if i=0 then {foundation 0 with y:= -W} else foundation i

theorem start_ok (h : Outside F) {W : ℤ} (hw : -(W:ℝ) ≤ localY (F 0)) (i : Index) :
    (start W i).Contains (F i) (origin F) := by
  unfold start
  split
  · subst i
    have p := h.location 0
    exact ⟨p.x,by simpa only [Int.cast_neg] using hw,p.t,p.X,p.Y,p.T⟩
  exact h.location i

def admissible (i : Index) : Bool := decide (i=0 ∨ i=3 ∨ i=4)

theorem connects_ok (h : Outside F) (ok : admissible i=true) : connects i F := by
  rcases of_decide_eq_true ok with rfl|rfl|rfl
  · exact h.tu
  · exact h.o4u
  exact h.uo5

end
end ElevenPilot.Clearing.Ring
