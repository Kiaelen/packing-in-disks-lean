module
public import WideRound

@[expose] public section
namespace LocalEleven
open ElevenRoot SquareGrid
noncomputable section
set_option maxHeartbeats 3400000

variable {a b : TileBox} {p q : Tile} {d e : Motion} {m r : ℝ} {i j g l c h z : ℤ}

def wallTest (a : TileBox) (s t : Bool) (i j g c h z : ℤ) : Bool :=
  let x := a.cx s t
  let y := a.cy s t
  let w := (x.times (bx a s t)).plus (y.times (byy a s t))
  decide (wallPass a s t i j g = true ∧
    closeCheck (times19 (byy a s t)) (10*scale) c = true ∧
    closeCheck (times19 (bx a s t).opp) (10*scale) h = true ∧
    closeCheck (adjust w (-942)) (1000*sqScale) z = true)

theorem wall_wide (hd : Bounded d m) (hp : p.Unit) (ha : a.Good p) (hr : r ≤ 5/2) (hr' : 0 ≤ r)
    (wall : ∀ z, closed (d.act p).pose 1 z → z.1^2+z.2^2 ≤ r^2)
    (s t : Bool) (H : p.cx s t ^2+p.cy s t ^2=(2*r)^2)
    (pass : wallTest a s t i j g c h z = true) :
    -(wideFee:ℝ)*m ≤ (i:ℝ)*d.dx+j*d.dy+g*d.s - 19000000000*d.dx*d.dx -
      19000000000*d.dy*d.dy+c*d.dx*d.s+h*d.dy*d.s+z*d.s*d.s := by
  simp only [wallTest,wallPass,decide_eq_true_eq] at pass
  have vx : scaled (a.cx s t) (p.cx s t) := ha.cx s t
  have vy : scaled (a.cy s t) (p.cy s t) := ha.cy s t
  have u := bx_has ha s t
  have v := byy_has ha s t
  have hw := wide_wall hd.wide hp hr hr' wall (corner_offset hp s t) (corner_square hp s t)
    (show p.cx s t = _ by unfold Tile.cx; ring)
    (show p.cy s t = _ by unfold Tile.cy; ring) H
  refine rounded_wide_wall hd hw ?_ ?_ ?_ (v.round19 pass.2.1) ?_ ?_
  · rw [neg_mul]; exact vx.twice.opp.near pass.1.1
  · rw [neg_mul]; exact vy.twice.opp.near pass.1.2.1
  · exact ((vx.times v).minus (vy.times u)).near pass.1.2.2
  · rw [neg_mul,← mul_neg]; exact u.opp.round19 pass.2.2.1
  · have hu := ((vx.times u).plus (vy.times v)).half pass.2.2.2
    convert hu using 1
    unfold ox oy
    push_cast
    ring

def tiltTest (a b : TileBox) (k f s t : Bool) (i j g l c h : ℤ) : Bool :=
  let u := a.nx k f
  let v := a.ny k f
  let x := (b.cx s t).minus a.x.twice
  let y := (b.cy s t).minus a.y.twice
  let z := (u.times y).minus (v.times x)
  let w := (v.times (bx b s t)).minus (u.times (byy b s t))
  let q := (u.times (bx b s t)).plus (v.times (byy b s t))
  decide (tiltPass a b k f s t i j g l = true ∧ checkBound z 71 = true ∧
    checkBound w 100 = true ∧ closeCheck (adjust q.opp 17) (1000*sqScale) c = true ∧
    closeCheck q sqScale h = true)

theorem tilted_wide (hd : Bounded d m) (he : Bounded e m) (hp : p.Unit) (hq : q.Unit)
    (ha : a.Good p) (hb : b.Good q) (dis : apart (d.act p).pose (e.act q).pose 1)
    (k f s t : Bool)
    (H : p.normalX k f*(q.cx s t-2*p.x)+p.normalY k f*(q.cy s t-2*p.y) = 1)
    (pass : tiltTest a b k f s t i j g l c h = true) :
    -(wideFee:ℝ)*m ≤ roundedBase d e i j g l + j*d.dx*d.s-i*d.dy*d.s-j*e.dx*d.s+i*e.dy*d.s -
      3900000000*d.s*d.s+c*e.s*e.s+h*d.s*e.s := by
  simp only [tiltTest,tiltPass,decide_eq_true_eq] at pass
  have u : scaled (a.nx k f) (p.normalX k f) := ha.nx k f
  have v : scaled (a.ny k f) (p.normalY k f) := ha.ny k f
  have hx : q.cx s t-2*p.x = gapX p q (ox q s t) := by unfold Tile.cx gapX ox; ring
  have hy : q.cy s t-2*p.y = gapY p q (oy q s t) := by unfold Tile.cy gapY oy; ring
  have x := scaled.minus (hb.cx s t) (scaled.twice ha.1)
  have y := scaled.minus (hb.cy s t) (scaled.twice ha.2.1)
  rw [hx] at x H
  rw [hy] at y H
  have z0 := (u.times y).minus (v.times x)
  have w := (v.times (bx_has hb s t)).minus (u.times (byy_has hb s t))
  have q0 := (u.times (bx_has hb s t)).plus (v.times (byy_has hb s t))
  have strip := z0.bound pass.2.1
  have small := w.bound pass.2.2.1
  norm_num at strip small
  have h0 := tilt_project hd.wide he.wide hp hq dis k f (corner_offset hq s t)
    (corner_square hq s t) H (by rw [show (0.71:ℝ)=71/100 by norm_num]; exact strip)
  have h1 := tilted_upper hd.wide he.wide (axes_unit hp k f) (corner_square hq s t) H small
  refine rounded_wide_tilt hd he ((sub_nonneg.mpr h0).trans h1)
    (u.twice.near pass.1.1) (v.twice.near pass.1.2.1)
    (z0.near pass.1.2.2.2.1) (w.near pass.1.2.2.2.2) ?_ (q0.near pass.2.2.2.2)
  have hh := q0.opp.half pass.2.2.2.1
  convert hh using 1
  push_cast
  ring

def parallelTest (a b : TileBox) (k f : Bool) (w i j g : ℤ) : Bool :=
  let u := a.nx k f
  let v := a.ny k f
  decide (flatPass a b k f w i j g = true ∧ sliceCheck (lineBox u v a w) u v = true ∧
    sliceCheck (lineBox u v b w) u v = true)

theorem parallel_wide (hd : Bounded d m) (he : Bounded e m) (hp : p.Unit) (_hq : q.Unit)
    (ha : a.Good p) (hb : b.Good q) (dis : apart (d.act p).pose (e.act q).pose 1)
    (k f : Bool) (w : ℤ) (hu : p.normalX k f = q.normalX k f)
    (hv : p.normalY k f = q.normalY k f)
    (hn : p.normalX k f*(q.x-p.x)+p.normalY k f*(q.y-p.y)=1)
    (pass : parallelTest a b k f w i j g = true)
    (last : flatEnd a b k f w l = true ∨ e.s=0) :
    -(wideFee:ℝ)*m ≤ roundedBase d e i j g l +
      j*d.dx*d.s-i*d.dy*d.s-j*e.dx*e.s+i*e.dy*e.s -
      4840000000*d.s*d.s-4840000000*e.s*e.s := by
  simp only [parallelTest,flatPass,decide_eq_true_eq] at pass
  have u : scaled (a.nx k f) (p.normalX k f) := ha.nx k f
  have v : scaled (a.ny k f) (p.normalY k f) := ha.ny k f
  have x := lineBox_has u v ha w
  have y := lineBox_has u v hb w
  have h1 := hd.wide.across_ok p _ _ w (slice_limit x u v pass.2.1)
  have h2 := he.wide.across_ok q _ _ w (slice_limit y u v pass.2.2)
  have h3 := slice_gap hd.wide he.wide hp dis k f w hu hv hn h1 h2
  have h4 := (hd.wide.rise_bounds h1).2.2
  have h5 := (he.wide.rise_bounds (show |-across e q (p.normalX k f) (p.normalY k f) w| ≤ 0.9676 by rw [abs_neg]; exact h2)).2.2
  refine rounded_wide_flat hd he ?_ (u.twice.near pass.1.1) (v.twice.near pass.1.2.1)
    (x.near pass.1.2.2.2.2) (last.imp_left fun hr => y.opp.near hr)
  unfold pairLinear flatCorrection
  unfold across at h3 h4 h5
  linarith only [h3,h4,h5]

end
end LocalEleven
