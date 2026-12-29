module
public import WideWall

@[expose] public section
namespace LocalEleven
open ElevenRoot SquareGrid
noncomputable section
set_option maxHeartbeats 3200000
variable {d e : Motion} {x y a b u v w : ℝ} {p q : Tile}

def tiltCorrection (d e : Motion) (u v a b : ℝ) : ℝ :=
  2*v*d.dx*d.s + (-2*u)*d.dy*d.s + (-2*v)*e.dx*d.s + 2*u*e.dy*d.s +
  (-0.39)*d.s*d.s + ((-(u*a+v*b))/2+0.017)*e.s*e.s + (u*a+v*b)*d.s*e.s

private theorem lean_back (hd : Wide d) (he : Wide e) (hu : u^2+v^2=1) :
    (d.c-1)*(1+u*(2*(e.dx-d.dx))+v*(2*(e.dy-d.dy))) ≤ -0.406*d.s^2 := by
  have h0 := proj1 (one_norm hu) (hd.diff he).1 (hd.diff he).2
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp h0).1 hd.remainder.1
  linarith only [h1,hd.remainder.2.2,sq_nonneg d.s]

private theorem arc_error (hd : Wide d) (he : Wide e) (hw : |w| ≤ 3/2) :
    w*d.c*(1-e.c) ≤ w/2*e.s^2+0.001*e.s^2 := by
  have h0 := mul_le_mul_of_nonneg_right hd.co.1 he.remainder.1
  have h1 := mul_le_mul_of_nonneg_right hd.co.2 he.remainder.1
  have h2 : |d.c*(1-e.c)-e.s^2/2| ≤ 0.0006*e.s^2 := by
    rw [abs_le]
    constructor <;> linarith only [h0,h1,he.remainder.2.2,he.valid.1,he.correction,sq_nonneg e.s]
  have h3 := mul_le_mul hw h2 (abs_nonneg _) (by norm_num)
  rw [← abs_mul,abs_le] at h3
  linarith only [h3,sq_nonneg e.s]

private theorem cross_error (hd : Wide d) (he : Wide e) (hw : |w| ≤ 1) :
    |w*((d.c-1)*e.s)| ≤ 0.016*d.s^2 := by
  have h0 := mul_le_mul hw (mul_le_mul (show |d.c-1| ≤ 0.501*d.s^2 by
    rw [abs_sub_comm,abs_of_nonneg hd.remainder.1]; exact hd.remainder.2.1)
      he.spin (abs_nonneg _) (by positivity)) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        zero_le_one
  rw [abs_mul,abs_mul]
  linarith only [h0,sq_nonneg d.s]

theorem tilted_upper (hd : Wide d) (he : Wide e) (hu : u^2+v^2=1)
    (ha : a^2+b^2=2) (hn : u*x+v*y=1) (hw : |v*a-u*b| ≤ 1) :
    projected d e u v x y a b - 1 ≤ linearGap d e u v x y a b + tiltCorrection d e u v a b := by
  have h0 : projected d e u v x y a b - 1 =
      linearGap d e u v x y a b + d.s*(2*u*(e.dy-d.dy)-2*v*(e.dx-d.dx)) +
      (d.c-1)*(1+u*(2*(e.dx-d.dx))+v*(2*(e.dy-d.dy))) +
      (-(u*a+v*b))*d.c*(1-e.c) + (u*a+v*b)*d.s*e.s +
      (v*a-u*b)*((d.c-1)*e.s)-(v*a-u*b)*((e.c-1)*d.s) := by
    unfold projected ex ey Motion.RX Motion.RY linearGap
    linear_combination d.c*hn
  have h1 := arc_error hd he (show |-(u*a+v*b)| ≤ 3/2 by rw [abs_neg]; exact unit_dot_bound hu ha)
  unfold tiltCorrection
  linarith only [h0,h1,lean_back hd he hu,abs_le.mp (cross_error hd he hw),
    abs_le.mp (cross_error he hd hw)]

theorem tilt_project (hd : Wide d) (he : Wide e) (hp : p.Unit) (hq : q.Unit)
    (dis : apart (d.act p).pose (e.act q).pose 1)
    (k f : Bool) (o : Offset q a b) (ha : a^2+b^2=2)
    (eq : p.normalX k f*gapX p q a + p.normalY k f*gapY p q b = 1)
    (strip : |p.normalX k f*gapY p q b - p.normalY k f*gapX p q a| ≤ 0.71) :
    1 ≤ projected d e (p.normalX k f) (p.normalY k f) (gapX p q a) (gapY p q b) a b := by
  obtain ⟨h1,h2⟩ := hd.corners he (axes_unit hp k f) ha eq strip
  by_contra! hn
  let z := point (e.act q) (e.RX a b) (e.RY a b)
  have ex' : 2*(z.1-(d.act p).x) = gapX p q a+ex d e a b := by
    simp only [z,point,Motion.act,gapX,ex]; ring
  have ey' : 2*(z.2-(d.act p).y) = gapY p q b+ey d e a b := by
    simp only [z,point,Motion.act,gapY,ey]; ring
  apply closed_avoid (p:=(e.act q).pose) (q:=(d.act p).pose)
    (he.valid.act hq) (swap_apart dis) (o.move he.valid).closed
  apply from_projections (d.act p) k f z
  · rw [ex',ey',(d.axis p k f).1,(d.axis p k f).2]
    exact abs_lt.mpr ⟨by unfold projected at h1; linarith only [h1],hn⟩
  · rw [ex',ey',(d.axis p k f).1,(d.axis p k f).2]
    exact h2

end
end LocalEleven
