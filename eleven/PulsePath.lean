module
public import BadgeThreshold
@[expose] public section

/-!
# A common outgoing separator for the two unequal prefixes

A potential is a lower bound indexed by the signed height of a line.
At the first common outer square, the maximum of the two lower
bounds is valid. Evaluating this maximum at a trial displacement K
costs at most max(0, K − L) where L is the true displacement.
-/
namespace ElevenPilot.Badge.Pulse
open Real Twelve Pressure StarterPanel
noncomputable section
set_option maxHeartbeats 1800000

abbrev Cost := ℝ → ℝ

def Turn (x y : Cost) : Prop :=
  ∀ {o : Square} {a r b s : ℝ}, Normalized o → ¬Inner o → o.far ≤ R^2 →
    Incoming o a r → Outgoing o b s → |r| ≤ 1157/1000 → |s| ≤ 1157/1000 →
      y s ≤ x r + (b-a)

def Start (f y : Cost) : Prop :=
  ∀ {o : Square} {a r b s : ℝ}, Normalized o → ¬Inner o → o.far ≤ R^2 →
    Incoming o a r → Outgoing o b s → -1/2 < r → r ≤ 1157/1000 → |s| ≤ 1157/1000 →
      y s ≤ -f r + (b-a)

def Reach (o : Square) (z : ℝ) (x : Cost) : Prop :=
  ∀ ⦃a r : ℝ⦄, Outgoing o a r → |r| ≤ 1157/1000 → z+x r ≤ a

def FaceBound (o : Square) (x : Cost) (k : ℝ) : Prop :=
  ∀ {a r : ℝ}, Incoming o a r → |r| ≤ 1157/1000 → k ≤ x r + o.θ-a

def join (x y : Cost) (K : ℝ) : Cost := fun r => max (x r) (y r+K-π/2)
def fare : Cost := Ledger.price ⟨100400,70400,22500,167940⟩

structure Prefix (f : Cost) where
  one : Cost
  two : Cost
  first : Start f one
  second : Turn one two

structure Sweep (K : ℝ) extends Prefix fare where
  three : Cost
  four : Cost
  five : Cost
  third : Turn two three
  fourth : Turn (join one three K) four
  fifth : Turn four five

variable {q t u o : Square} {K L w z : ℝ} {f g x y : Cost} {b c : Bool}

theorem start {n : ℕ} (h : Band q t (n+1)) (p : Lead f q z)
    (s : Start f x) : Reach (h.site 0) (q.θ+z) x := by
  intro a r hp hr
  obtain ⟨m,d,hd⟩ := starter h.left (h.norm 0) (h.outer 0) (h.before 0)
  have h₀ := p (h.norm 0) (h.outer 0) (h.far 0) hd (h.range 0).1
  have h₁ := s (h.norm 0) (h.outer 0) (h.far 0) hd.enter hp hd.near hd.far hr
  linarith only [h₀,h₁]

theorem pass {n : ℕ} (h : Band q t n) {i j : Fin n} (hj : i < j)
    (s : Turn x y) (p : Reach (h.site i) z x) : Reach (h.site j) z y := by
  intro a r ha hr
  obtain ⟨m,d,hd⟩ := h.split_line i j hj
  have hp := s (h.norm j) (h.outer j) (h.far j) hd.enter ha hd.height hr
  linarith only [hp,p hd.exit hd.height]

theorem blend (px : Reach o w x) (py : Reach o (w+L-π/2) y) :
    Reach o (w+min 0 (L-K)) (join x y K) := by
  intro a r ha hr
  rw [join,add_max]
  apply max_le
  · linarith only [px ha hr,min_le_left (0:ℝ) (L-K)]
  · linarith only [py ha hr,min_le_right (0:ℝ) (L-K)]

theorem finish {n : ℕ} (h : Band q t n) {i j : Fin n} (hj : i < j)
    (p : Reach (h.site i) z x) (v : FaceBound (h.site j) x w) :
    z+w ≤ (h.site j).θ := by
  obtain ⟨m,d,hd⟩ := h.split_line i j hj
  linarith only [p hd.exit hd.height,v hd.enter hd.height]

theorem two (h : Band q t 6) (p : Lead f q z) (s : Prefix f) :
    Reach (h.site 1) (q.θ+z) s.two :=
  pass h (i:=0) (j:=1) (by decide) s.second (start h p s.first)

theorem left (h : Ridge q t u b c) (s : Sweep K)
    (ht : Lead fare t z) (hu : Lead fare u w) :
    Reach (h.leftPath.site 4) (u.θ+w+min 0 (t.θ+z-(u.θ+w)+π/2-K)) s.five := by
  have hh := two h.leftPath ht s.toPrefix
  have hp := pass h.leftPath (i:=1) (j:=2) (by decide) s.third hh
  have hv := start h.rightPath hu s.first
  rw [←h.common₀] at hv
  have hx := blend (K:=K) (L:=t.θ+z-(u.θ+w)+π/2) hv
    (show Reach (h.leftPath.site 2) (u.θ+w+(t.θ+z-(u.θ+w)+π/2)-π/2) s.three by
      rw [show u.θ+w+(t.θ+z-(u.θ+w)+π/2)-π/2=t.θ+z by ring];exact hp)
  exact pass h.leftPath (i:=3) (j:=4) (by decide) s.fifth
    (pass h.leftPath (i:=2) (j:=3) (by decide) s.fourth hx)

def pivot (h : Ridge q t u b c) : Square := mirror (h.leftPath.site 5)

theorem pivot_eq (h : Ridge q t u b c) :
    pivot h = h.rightPath.reflect.site 2 := congrArg mirror h.common₃

theorem upper (h : Ridge q t u b c) (s : Sweep K) (x : ℝ)
    (hl : FaceBound (mirror (pivot h)) s.five x) :
    let e := t.θ-q.θ+axis b-π
    let A := (face t (!b)).a
    let B := (face (mirror t) b).a
    let L := rate*(A+B-1)
    let θ := (pivot h).θ+q.θ+2*π
    θ+e+rate*(3/2-A)+x+min 0 (L-K) ≤ π/2 := by
  let z := axis b+rate*((face (mirror t) b).a+1/2)
  let w := axis c+rate*((face (mirror u) c).a+1/2)
  have r := left h s (z:=z) (w:=w) (h.first.lead_forward 167940) (h.third.lead_forward 167940)
  rw [pivot,show ∀ p, mirror (mirror p) = p from fun p => by simp [mirror]] at hl
  have hz := finish h.leftPath (i:=4) (j:=5) (by decide) r hl
  have hw := nominal_pair h
  dsimp only
  rw [show (pivot h).θ = -(h.leftPath.site 5).θ by rfl]
  unfold z w at hz
  rcases le_total 0 (t.θ+(axis b+rate*((face (mirror t) b).a+1/2))-
    (u.θ+(axis c+rate*((face (mirror u) c).a+1/2)))+π/2-K) with h₀|h₀
  · rw [min_eq_left h₀] at hz
    linarith only [hz,hw,axis_flip b,
      min_le_left (0:ℝ) (rate*((face t (!b)).a+(face (mirror t) b).a-1)-K)]
  · rw [min_eq_right h₀] at hz
    linarith only [hz,min_le_right (0:ℝ) (rate*((face t (!b)).a+(face (mirror t) b).a-1)-K)]

theorem lower (h : Ridge q t u b c) (s : Prefix f) (y : ℝ)
    (hr : FaceBound (pivot h) s.two y)
    (ht : Lead f (mirror (jump t 1)) (axis (!b)+rate*((face t (!b)).a+1/2))) :
    let e := t.θ-q.θ+axis b-π
    let A := (face t (!b)).a
    let θ := (pivot h).θ+q.θ+2*π
    (-π/2)-e+rate*(A+1/2)+y ≤ θ := by
  rw [pivot_eq h] at hr ⊢
  have r := finish h.rightPath.reflect (i:=1) (j:=2) (by decide)
    (two h.rightPath.reflect ht s) hr
  rw [show (mirror (jump t 1)).θ = -(t.θ+(1:ℤ)*(2*π)) by rfl] at r
  push_cast at r
  dsimp only
  linarith only [r,axis_flip b]

end
end ElevenPilot.Badge.Pulse
