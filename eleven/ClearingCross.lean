module
public import ClearingWindow
@[expose] public section

/-! ## Strict intersection on a frame-angle interval -/
namespace ElevenPilot.Clearing.Ring
open Real Twelve Short Twelve.Three
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

def Window.pair (d : Window) (w a b : Span) : Bool :=
  d.still w.l a b && d.still (-w.h) a.inv b.inv

theorem pair_ok {d : Window} {w a b : Span} {t x y v : ℝ}
    (hd : d.holds t) (hw : w.contains v) (ha : a.contains x) (hb : b.contains y)
    (ok : d.pair w a b = true) :
    |x*cos t+y*sin t-v| < 500000*(1+|cos t|+|sin t|) := by
  rw [Window.pair,Bool.and_eq_true] at ok
  have r := still_ok hd ha hb ok.1
  have l := still_ok hd ha.inv hb.inv ok.2
  rw [Int.cast_neg] at l
  exact abs_lt.mpr ⟨by linarith only [l,hw.2],by linarith only [r,hw.1]⟩

def horiz (b : Bin) : Span := ⟨b.x,b.X⟩
def vert (b : Bin) : Span := ⟨b.y,b.Y⟩

def Window.test (d : Window) (a b : Bin) : Bool :=
  d.pair (horiz a) (horiz b) (vert b).inv &&
  d.pair (vert a) (vert b) (horiz b) &&
  d.pair (horiz b) (horiz a) (vert a) &&
  d.pair (vert b) (vert a) (horiz a).inv

variable {q p : Square} {u : ℝ} {a b : Bin}

theorem test_ok {d : Window} (hd : d.holds (p.θ-q.θ))
    (ha : a.Contains q u) (hb : b.Contains p u)
    (h : ∀ z, q.inside z → ¬p.inside z) (ok : d.test a b=true) : False := by
  have ax : (horiz a).contains (localX q) := ⟨ha.x,ha.X⟩
  have ay : (vert a).contains (localY q) := ⟨ha.y,ha.Y⟩
  have bx : (horiz b).contains (localX p) := ⟨hb.x,hb.X⟩
  have by' : (vert b).contains (localY p) := ⟨hb.y,hb.Y⟩
  simp only [Window.test,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨c,f⟩,g⟩,j⟩ := ok
  have m := abs_lt.mp (pair_ok hd ax bx by'.inv c)
  have n := abs_lt.mp (pair_ok hd ay by' bx f)
  have r := abs_lt.mp (pair_ok hd bx ax ay g)
  have s := abs_lt.mp (pair_ok hd by' ay ax.inv j)
  unfold localX localY at m n r s
  have t := sat h
  simp only [le_abs] at t
  rcases t with (t|t)|(t|t)|(t|t)|(t|t)
  · linarith only [m.2,t]
  · linarith only [m.1,t]
  · linarith only [n.2,t]
  · linarith only [n.1,t]
  · linarith only [r.1,t]
  · linarith only [r.2,t]
  · linarith only [s.1,t]
  · linarith only [s.2,t]

def interval (x y : ℤ) : Window :=
  ⟨x,y,decide (x+y < -5760 ∨ 5760 < x+y),decide (x+y < 0 ∨ 11520 < x+y)⟩

def knot (x v : ℤ) := min v (2880*(x/2880+1))

def spanTest (a b : Bin) (u : ℤ) : ℕ → ℤ → Bool
  | 0, x => decide (u < x)
  | n+1, x =>
    let y := min (knot x u) (x+2880)
    decide (-5760 ≤ x ∧ x≤y ∧ y≤8640 ∧ y-x≤2880) &&
    (interval x y).test a b &&
    (decide (u ≤ y) || spanTest a b u n y)

theorem spanTest_ok (ha : a.Contains q u) (hb : b.Contains p u)
    (h : ∀ z, q.inside z → ¬p.inside z)
    {n : ℕ} {l r : ℤ} (hl : degrees l ≤ p.θ-q.θ) (hr : p.θ-q.θ ≤ degrees r)
    (ok : spanTest a b r n l=true) : False := by
  induction n generalizing l with
  | zero =>
    rw [spanTest,decide_eq_true_eq] at ok
    have e := degrees_mono (show r+1 ≤ l by omega)
    rw [degrees_add] at e
    have p : 0 < degrees 1 := by simpa [degrees] using unit_pos
    linarith only [e,p,hl,hr]
  | succ n ih =>
    simp only [spanTest,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨v,w,x,y⟩,z⟩,m⟩ := ok
    let t := min (knot l r) (l+2880)
    rcases le_total (p.θ-q.θ) (degrees t) with lo|hi
    · exact test_ok (d:=interval l t) ⟨v,x,w,y,hl,lo⟩ ha hb h z
    rcases m with m|m
    · exact test_ok (d:=interval l t) ⟨v,x,w,y,hl,hr.trans (degrees_mono m)⟩ ha hb h z
    exact ih hi m

end
end ElevenPilot.Clearing.Ring
