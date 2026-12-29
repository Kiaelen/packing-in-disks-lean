module
public import ClearingChord
@[expose] public section

/-! ## Enclosures at the endpoints of a frame-angle interval -/
namespace ElevenPilot.Clearing.Ring
open Real Twelve Short Twelve.Three
noncomputable section
set_option maxHeartbeats 2400000

structure Span where
  l : ℤ
  h : ℤ

def Span.contains (a : Span) (x : ℝ) := a.l≤x ∧ x≤a.h
def Span.inv (a : Span) : Span := ⟨-a.h,-a.l⟩
def Span.shift (a : Span) (k : ℤ) : Span := ⟨a.l-k,a.h-k⟩
def Span.peak (a b : Span) :=
  max (max (b.l*a.l) (b.h*a.l)) (max (b.l*a.h) (b.h*a.h))

variable {a b : Span} {x y : ℝ}
theorem Span.contains.inv (h : a.contains x) : a.inv.contains (-x) := by
  simpa [Span.inv,Span.contains] using And.intro h.2 h.1

theorem Span.contains.shift (h : a.contains x) (k : ℤ) :
    (a.shift k).contains (x-k) := by
  simpa [Span.shift,Span.contains] using h

private theorem edge (k : ℤ) (h : a.contains x) :
    x*k ≤ ((max (a.l*k) (a.h*k) : ℤ):ℝ) := by
  push_cast
  rcases le_total 0 (k:ℝ) with u | u
  · exact (mul_le_mul_of_nonneg_right h.2 u).trans (le_max_right _ _)
  exact (mul_le_mul_of_nonpos_right h.1 u).trans (le_max_left _ _)

theorem Span.contains.peak (hx : a.contains x) (hy : b.contains y) :
    x*y ≤ (a.peak b : ℝ) := by
  unfold Span.peak
  rw [Int.cast_max]
  rcases le_total 0 y with s | s
  · apply le_trans _ (le_max_right _ _)
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hx.2 s).trans (edge _ hy)
  apply le_trans _ (le_max_left _ _)
  rw [mul_comm]
  exact (mul_le_mul_of_nonpos_left hx.1 s).trans (edge _ hy)

def co (k : ℤ) : Span := ⟨Chord.height 1 0 k,-Chord.height (-1) 0 k⟩
def si (k : ℤ) : Span := ⟨Chord.height 0 1 k,-Chord.height 0 (-1) k⟩

theorem co_ok {k : ℤ} (l : -5760 ≤ k) (h : k ≤ 8640) :
    (co k).contains (100000000*cos (degrees k)) := by
  have p := Chord.height_bound 1 0 k l h
  have q := Chord.height_bound (-1) 0 k l h
  norm_num [Chord.H,Chord.projection,co,Span.contains] at p q ⊢
  constructor <;> linarith only [p,q]

theorem si_ok {k : ℤ} (l : -5760 ≤ k) (h : k ≤ 8640) :
    (si k).contains (100000000*sin (degrees k)) := by
  have p := Chord.height_bound 0 1 k l h
  have q := Chord.height_bound 0 (-1) k l h
  norm_num [Chord.H,Chord.projection,si,Span.contains] at p q ⊢
  constructor <;> linarith only [p,q]

def gross (A B : Span) (k : ℤ) := A.peak (co k) + B.peak (si k)

theorem gross_ok (ha : a.contains x) (hb : b.contains y) {k : ℤ}
    (l : -5760 ≤ k) (h : k ≤ 8640) :
    100000000*wave x y (degrees k) ≤ gross a b k := by
  rw [gross,Int.cast_add,wave]
  linarith only [ha.peak (co_ok l h),hb.peak (si_ok l h)]

structure Window where
  lo : ℤ
  hi : ℤ
  c : Bool
  s : Bool

def charge (c : Bool) : ℤ := if c then -500000 else 500000

theorem charge_ok (c : Bool) (v : ℝ) : (charge c:ℝ)*v ≤ 500000*|v| := by
  cases c <;> norm_num [charge] <;> linarith only [le_abs_self v,neg_le_abs v]

def Window.still (d : Window) (w : ℤ) (A B : Span) : Bool :=
  let U := A.shift (charge d.c)
  let V := B.shift (charge d.s)
  let k := roof d.lo d.hi (w+500000)
  decide (gross U V d.lo < k ∧ gross U V d.hi < k)

structure Window.holds (d : Window) (t : ℝ) : Prop where
  start : -5760 ≤ d.lo
  finish : d.hi ≤ 8640
  sorted : d.lo ≤ d.hi
  step : d.hi-d.lo ≤ 2880
  left : degrees d.lo ≤ t
  right : t ≤ degrees d.hi

theorem still_ok {d : Window} {w : ℤ} {t : ℝ} (h : d.holds t)
    (hx : a.contains x) (hy : b.contains y) (ok : d.still w a b=true) :
    x*cos t+y*sin t-w < 500000*(1+|cos t|+|sin t|) := by
  simp only [Window.still,decide_eq_true_eq] at ok
  have m := hx.shift (charge d.c)
  have n := hy.shift (charge d.s)
  have p := (gross_ok m n h.start (h.sorted.trans h.finish)).trans_lt
    (Int.cast_lt (R:=ℝ) |>.mpr ok.1)
  have q := (gross_ok m n (h.start.trans h.sorted) h.finish).trans_lt
    (Int.cast_lt (R:=ℝ) |>.mpr ok.2)
  have r := roof_ok h.left h.right h.sorted h.step p q
  rw [wave,Int.cast_add] at r
  norm_num only [Int.cast_ofNat] at r
  linarith only [r,charge_ok d.c (cos t),charge_ok d.s (sin t)]

end
end ElevenPilot.Clearing.Ring
