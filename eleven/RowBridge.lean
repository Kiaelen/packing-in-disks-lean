module
public import RowIntervals

@[expose] public section
namespace LocalEleven
open ElevenRoot SquareGrid Quadratic
noncomputable section
set_option maxHeartbeats 2400000

variable {a b : TileBox} {p q : Tile} {d e : Motion} {m r : ℝ} {i j g l : ℤ}

def wallPass (a : TileBox) (s t : Bool) (i j g : ℤ) : Bool :=
  let x := a.cx s t
  let y := a.cy s t
  let z := (x.times (byy a s t)).minus (y.times (bx a s t))
  decide (closeCheck x.twice.opp scale i = true ∧ closeCheck y.twice.opp scale j = true ∧
    closeCheck z sqScale g = true)

theorem wall_row (hd : d.Small m) (hp : p.Unit) (ha : a.Good p) (hr : r ≤ 5/2) (hr' : 0 ≤ r)
    (wall : ∀ z, closed (d.act p).pose 1 z → z.1^2+z.2^2 ≤ r^2)
    (s t : Bool) (h : p.cx s t ^2+p.cy s t ^2=(2*r)^2)
    (pass : wallPass a s t i j g = true) :
    -(E:ℝ)*m ≤ (i:ℝ)*d.dx+j*d.dy+g*d.s := by
  simp only [wallPass,decide_eq_true_eq] at pass
  have vx : scaled (a.cx s t) (p.cx s t) := ha.cx s t
  have vy : scaled (a.cy s t) (p.cy s t) := ha.cy s t
  have rw0 := wall_necessary hd hp hr hr' wall (corner_offset hp s t)
    (show p.cx s t = _ by unfold Tile.cx; ring)
    (show p.cy s t = _ by unfold Tile.cy; ring) h
  refine rounded_wall hd rw0 ?_ ?_ ?_
  · rw [neg_mul]; exact vx.twice.opp.near pass.1
  · rw [neg_mul]; exact vy.twice.opp.near pass.2.1
  · exact ((vx.times (byy_has ha s t)).minus (vy.times (bx_has ha s t))).near pass.2.2

def tiltPass (a b : TileBox) (k f s t : Bool) (i j g l : ℤ) : Bool :=
  let u := a.nx k f
  let v := a.ny k f
  let x := (b.cx s t).minus a.x.twice
  let y := (b.cy s t).minus a.y.twice
  let z := (u.times y).minus (v.times x)
  let w := (v.times (bx b s t)).minus (u.times (byy b s t))
  decide (closeCheck u.twice scale i = true ∧ closeCheck v.twice scale j = true ∧
    stripCheck z = true ∧ closeCheck z sqScale g = true ∧ closeCheck w sqScale l = true)

theorem tilted_row (hd : d.Small m) (he : e.Small m) (hp : p.Unit) (hq : q.Unit)
    (ha : a.Good p) (hb : b.Good q) (dis : apart (d.act p).pose (e.act q).pose 1)
    (k f s t : Bool)
    (h : p.normalX k f*(q.cx s t-2*p.x)+p.normalY k f*(q.cy s t-2*p.y) = 1)
    (pass : tiltPass a b k f s t i j g l = true) :
    -(E:ℝ)*m ≤ (i:ℝ)*(e.dx-d.dx)+j*(e.dy-d.dy)+g*d.s+l*e.s := by
  simp only [tiltPass,decide_eq_true_eq] at pass
  have u : scaled (a.nx k f) (p.normalX k f) := ha.nx k f
  have v : scaled (a.ny k f) (p.normalY k f) := ha.ny k f
  have hx : q.cx s t-2*p.x = gapX p q (ox q s t) := by unfold Tile.cx gapX ox; ring
  have hy : q.cy s t-2*p.y = gapY p q (oy q s t) := by unfold Tile.cy gapY oy; ring
  have x := scaled.minus (hb.cx s t) (scaled.twice ha.1)
  have y := scaled.minus (hb.cy s t) (scaled.twice ha.2.1)
  rw [hx] at x h
  rw [hy] at y h
  have z := (u.times y).minus (v.times x)
  have w := (v.times (bx_has hb s t)).minus (u.times (byy_has hb s t))
  have h0 := necessary hd he hp hq dis k f (corner_offset hq s t) h (z.strip pass.2.2.1)
  exact rounded_pair hd he h0 (u.twice.near pass.1) (v.twice.near pass.2.1)
    (z.near pass.2.2.2.1) (Or.inl (w.near pass.2.2.2.2))

def flatPass (a b : TileBox) (k f : Bool) (w i j g : ℤ) : Bool :=
  let u := a.nx k f
  let v := a.ny k f
  let x := lineBox u v a w
  let y := lineBox u v b w
  decide (closeCheck u.twice scale i = true ∧ closeCheck v.twice scale j = true ∧
    stripCheck x = true ∧ stripCheck y = true ∧ closeCheck x sqScale g = true)
def flatEnd (a b : TileBox) (k f : Bool) (w l : ℤ) : Bool :=
  closeCheck (lineBox (a.nx k f) (a.ny k f) b w).opp sqScale l

theorem parallel_row (hd : d.Small m) (he : e.Small m) (hp : p.Unit) (hq : q.Unit)
    (ha : a.Good p) (hb : b.Good q) (dis : apart (d.act p).pose (e.act q).pose 1)
    (k f : Bool) (w : ℤ) (hu : p.normalX k f = q.normalX k f)
    (hv : p.normalY k f = q.normalY k f)
    (hn : p.normalX k f*(q.x-p.x)+p.normalY k f*(q.y-p.y)=1)
    (pass : flatPass a b k f w i j g = true)
    (last : flatEnd a b k f w l = true ∨ e.s=0) :
    -(E:ℝ)*m ≤ (i:ℝ)*(e.dx-d.dx)+j*(e.dy-d.dy)+g*d.s+l*e.s := by
  simp only [flatPass,decide_eq_true_eq] at pass
  have u : scaled (a.nx k f) (p.normalX k f) := ha.nx k f
  have v : scaled (a.ny k f) (p.normalY k f) := ha.ny k f
  have x := lineBox_has u v ha w
  have y := lineBox_has u v hb w
  exact flat_row hd he hp hq dis k f w hu hv hn (x.strip pass.2.2.1) (y.strip pass.2.2.2.1)
    (u.twice.near pass.1) (v.twice.near pass.2.1) (x.near pass.2.2.2.2)
    (last.imp_left fun h => y.opp.near h)

end
end LocalEleven
