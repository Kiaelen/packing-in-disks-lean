module
public import LocalEleven
@[expose] public section

/-!
## Radius-dependent local tests

The doubled corner coordinates have squared length 4 R² at contact.
At radius ρ the upper bound is 4 ρ². Dividing the expansion by two
gives an additive cost of 2 (ρ²−R²) on wall rows only. For the linear
table the remainder keeps its quadratic dependence on the norm.
Generated from the fixed-radius tests by stable_rows.py.
-/
namespace LocalEleven
open Quadratic ElevenRoot SquareGrid
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace Deviation

structure Stage (t : Vec 26) (h : ℝ) (ds : Moves) (r : ℝ) : Prop where
  en : Enclosed t
  ct : Contacts t
  chart : Within ds
  height : Height h
  pack : Packing (moved t h ds) 1 r
  lower : t 25 ≤ r

section
variable {t : Vec 26} {h r : ℝ} {ds : Moves}

theorem Stage.unit (z : Stage t h ds r) (i : Fin 11) : (board t h i).Unit :=
  units z.ct h i

theorem Stage.good (z : Stage t h ds r) (i : Fin 11) :
    (wideChart i).Good (board t h i) := wideGood z.en z.height i

theorem Stage.upper (z : Stage t h ds r) : t 25 ≤ 5/2 := by
  linarith only [radius_bounds z.en]

theorem Stage.positive (z : Stage t h ds r) : 0 ≤ t 25 := by
  linarith only [radius_bounds z.en]

theorem Stage.bd (z : Stage t h ds r) (i : Fin 11) : Bounded (ds i) (size ds) :=
  bounded z.chart i

theorem Stage.fix (z : Stage t h ds r) : (ds 6).s = 0 := z.chart.axis

end

variable {R ρ : ℝ}

section
variable {d : Motion} {p : Tile} {x y a b r : ℝ}

private theorem stability (_hd : Wide d) (h1 : a^2+b^2=2) :
    0.95*((2*d.dx-d.s*b)^2+(2*d.dy+d.s*a)^2)-38*(1-d.c)^2 ≤
    (2*d.dx+(d.RX a b-a))^2+(2*d.dy+(d.RY a b-b))^2 := by
  let u := 2*d.dx-d.s*b
  let v := 2*d.dy+d.s*a
  let w := 1-d.c
  have hx : 2*d.dx+(d.RX a b-a)=u-w*a := by unfold u w Motion.RX; ring
  have hy : 2*d.dy+(d.RY a b-b)=v-w*b := by unfold v w Motion.RY; ring
  rw [hx,hy]
  change 0.95*(u^2+v^2)-38*w^2 ≤ _
  have he := congrArg (fun z : ℝ => z*w^2) h1
  linarith only [he,sq_nonneg (u-20*w*a),sq_nonneg (v-20*w*b)]

theorem wide_wall (hd : Wide d) (hp : p.Unit) (hr : r ≤ 5/2) (hr' : 0 ≤ r)
    (wall : ∀ z, closed (d.act p).pose 1 z → z.1^2+z.2^2 ≤ ρ^2)
    (o : Offset p a b) (ha : a^2+b^2=2) (hx : x = 2*p.x+a) (hy : y = 2*p.y+b)
    (h : x^2+y^2=(2*r)^2) :
    -2*(ρ^2-r^2) ≤ linearWall d x y a b + wallCorrection d x y a b := by
  have hx' : |x| ≤ 5 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg y]
  have hy' : |y| ≤ 5 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
  obtain ⟨ab,bb⟩ := o.small hp
  have ha' := (abs_le.mp (dot_bound hx' hy' ab bb)).2
  have norm := mul_le_mul_of_nonneg_right ha' (sq_nonneg (1-d.c))
  have z := wall _ (o.move hd.valid).closed
  have z' : (x+(2*d.dx+(d.RX a b-a)))^2+
      (y+(2*d.dy+(d.RY a b-b)))^2 ≤ (2*ρ)^2 := by
    simp only [point,Motion.act] at z
    rw [hx,hy]
    linarith only [z]
  have lhs : -2*(ρ^2-r^2) ≤ linearWall d x y a b + (1-d.c)*(x*a+y*b) -
      ((2*d.dx+(d.RX a b-a))^2+(2*d.dy+(d.RY a b-b))^2)/2 := by
    unfold linearWall Motion.RX Motion.RY
    unfold Motion.RX Motion.RY at z'
    linarith only [z',h]
  have e : 1-d.c = d.s^2/2+(1-d.c)^2/2 := by linarith only [hd.valid.1]
  have h2 := congrArg (fun w : ℝ => w*(x*a+y*b)) e
  have h3 := congrArg (fun w : ℝ => w*d.s^2) ha
  unfold wallCorrection
  linarith only [lhs,stability hd ha,norm,h2,h3,hd.correction,sq_nonneg d.s]

end

section
variable {d e : Motion} {a b u v x y m p q : ℝ} {i j k l r s z : ℤ}

theorem rounded_wide_wall (hd : Bounded d m)
    (h0 : -2*(ρ^2-R^2) ≤ linearWall d x y a b + wallCorrection d x y a b)
    (hi : Near i (-2*x)) (hj : Near j (-2*y)) (hk : Near k (x*b-y*a))
    (hr : Near r (1.9*b)) (hs : Near s (-1.9*a)) (hz : Near z ((x*a+y*b)/2-0.942)) :
    -(wideFee:ℝ)*m - 20000000000*(ρ^2-R^2) ≤ (i:ℝ)*d.dx+j*d.dy+k*d.s - 19000000000*d.dx*d.dx -
      19000000000*d.dy*d.dy+r*d.dx*d.s+s*d.dy*d.s+z*d.s*d.s := by
  have h := mul_le_mul_of_nonneg_left h0 (by norm_num [S] : (0:ℝ) ≤ S)
  unfold linearWall wallCorrection at h
  have a0 := hi.down hd.x
  have b0 := hj.down hd.y
  have c0 := hk.down hd.spin
  have d0 := hr.down (hd.times hd.x)
  have e0 := hs.down (hd.times hd.y)
  have f0 := hz.down (hd.times hd.spin)
  norm_num only [wideFee,S,Int.cast_ofNat] at a0 b0 c0 d0 e0 f0 h ⊢
  linarith only [h,a0,b0,c0,d0,e0,f0,hd.nonneg]

end

section
variable {a b : TileBox} {p q : Tile} {d e : Motion} {m r : ℝ} {i j g l c h z : ℤ}

theorem wall_wide (hd : Bounded d m) (hp : p.Unit) (ha : a.Good p) (hr : r ≤ 5/2) (hr' : 0 ≤ r)
    (wall : ∀ z, closed (d.act p).pose 1 z → z.1^2+z.2^2 ≤ ρ^2)
    (s t : Bool) (H : p.cx s t ^2+p.cy s t ^2=(2*r)^2)
    (pass : wallTest a s t i j g c h z = true) :
    -(wideFee:ℝ)*m - 20000000000*(ρ^2-r^2) ≤ (i:ℝ)*d.dx+j*d.dy+g*d.s - 19000000000*d.dx*d.dx -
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

end

section
variable {p q : Tile} {a b x y m r : ℝ} {d e : Motion}

theorem wall_necessary (hd : d.Small m) (hp : p.Unit) (hr : r ≤ 5/2) (hr' : 0 ≤ r)
    (wall : ∀ z, closed (d.act p).pose 1 z → z.1^2+z.2^2 ≤ ρ^2)
    (o : Offset p a b) (hx : x = 2*p.x+a) (hy : y = 2*p.y+b)
    (h : x^2+y^2=(2*r)^2) : -40*m^2 - 2*(ρ^2-r^2) ≤ linearWall d x y a b := by
  have hx' : |x| ≤ 5 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg y]
  have hy' : |y| ≤ 5 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
  obtain ⟨ha,hb⟩ := o.small hp
  have h1 := mul_le_mul hd.co (dot_bound hx' hy' ha hb) (abs_nonneg _) (sq_nonneg _)
  rw [← abs_mul,abs_le] at h1
  let dx := 2*d.dx + (d.RX a b-a)
  let dy := 2*d.dy + (d.RY a b-b)
  have z := wall _ (o.move hd.valid).closed
  have z' : (x+dx)^2+(y+dy)^2 ≤ (2*ρ)^2 := by
    simp only [point,Motion.act] at z
    unfold dx dy
    rw [hx,hy]
    linarith only [z]
  have w : x*dx+y*dy ≤ 2*(ρ^2-r^2) := by
    nlinarith only [z',h,sq_nonneg dx,sq_nonneg dy]
  have id : linearWall d x y a b = (d.c-1)*(x*a+y*b)-(x*dx+y*dy) := by
    unfold linearWall dx dy Motion.RX Motion.RY
    ring
  linarith only [id,h1,w,sq_nonneg m]

theorem rounded_wall (hd : d.Small m) (h : -40*m^2 - 2*(ρ^2-r^2) ≤ linearWall d x y a b)
    {i j k : ℤ} (hi : Near i (-2*x)) (hj : Near j (-2*y)) (hk : Near k (x*b-y*a)) :
    -(400000000000*m^2 + 6*m) - 20000000000*(ρ^2-r^2) ≤ (i:ℝ)*d.dx+j*d.dy+k*d.s := by
  have z := mul_le_mul_of_nonneg_left h (by norm_num [S] : (0:ℝ) ≤ S)
  unfold linearWall at z
  have h1 := hi.down hd.x
  have h2 := hj.down hd.y
  have h3 := hk.down hd.spin
  norm_num only [S,Int.cast_ofNat] at h1 h2 h3 z ⊢
  linarith only [h1,h2,h3,z,hd.nonneg]

theorem rounded_pair (hd : d.Small m) (he : e.Small m) {u v : ℝ}
    (h : -40*m^2 ≤ linearGap d e u v x y a b) {i j k l : ℤ}
    (hi : Near i (2*u)) (hj : Near j (2*v)) (hk : Near k (u*y-v*x))
    (hl : Near l (v*a-u*b) ∨ e.s=0) :
    -(400000000000*m^2 + 6*m) ≤ (i:ℝ)*(e.dx-d.dx)+j*(e.dy-d.dy)+k*d.s+l*e.s := by
  have z := mul_le_mul_of_nonneg_left h (by norm_num [S] : (0:ℝ) ≤ S)
  have hx : |e.dx-d.dx| ≤ 2*m := (abs_sub _ _).trans (by linarith [he.x,hd.x])
  have hy : |e.dy-d.dy| ≤ 2*m := (abs_sub _ _).trans (by linarith [he.y,hd.y])
  have hs : (S:ℝ)*((v*a-u*b)*e.s)-m ≤ l*e.s := by
    rcases hl with h|h
    · exact h.down he.spin
    · simpa only [h,mul_zero,zero_sub,neg_nonpos] using hd.nonneg
  unfold linearGap at z
  have h1 := hi.down hx
  have h2 := hj.down hy
  have h3 := hk.down hd.spin
  norm_num only [S,Int.cast_ofNat] at h1 h2 h3 hs z ⊢
  linarith only [h1,h2,h3,hs,z]

end

section
variable {p q : Tile} {d e : Motion} {m : ℝ}

theorem flat_row (hd : d.Small m) (he : e.Small m) (hp : p.Unit) (hq : q.Unit)
    (dis : apart (d.act p).pose (e.act q).pose 1)
    (k f : Bool) (w : ℤ)
    (hu : p.normalX k f = q.normalX k f) (hv : p.normalY k f = q.normalY k f)
    (hn : p.normalX k f*(q.x-p.x)+p.normalY k f*(q.y-p.y)=1)
    (ht : |along (p.normalX k f) (p.normalY k f) p w| ≤ 98/100)
    (hs : |along (p.normalX k f) (p.normalY k f) q w| ≤ 98/100)
    {i j r l : ℤ} (hi : Near i (2*p.normalX k f)) (hj : Near j (2*p.normalY k f))
    (hr : Near r (along (p.normalX k f) (p.normalY k f) p w))
    (hl : Near l (-along (p.normalX k f) (p.normalY k f) q w) ∨ e.s=0) :
    -(400000000000*m^2 + 6*m) ≤ (i:ℝ)*(e.dx-d.dx)+j*(e.dy-d.dy)+r*d.s+l*e.s := by
  let u := p.normalX k f
  let v := p.normalY k f
  let a := -u-v*along u v q w
  let b := -v+u*along u v q w
  have h0 : u^2+v^2=1 := axes_unit hp k f
  have h1 : u*a+v*b = -1 := by unfold a b; linear_combination -h0
  have h2 : u*b-v*a = along u v q w := by
    unfold a b
    linear_combination along u v q w * h0
  have o : Offset q a b := by
    apply offset_from_axis k f
    · rw [← hu,← hv]
      exact h1
    · rw [← hu,← hv,h2]
      exact hs
  have h3 : u*gapX p q a+v*gapY p q b=1 := by
    change u*(q.x-p.x)+v*(q.y-p.y)=1 at hn
    unfold gapX gapY
    linarith only [hn,h1]
  have h4 : u*gapY p q b-v*gapX p q a=along u v p w := by
    unfold along at *
    unfold gapX gapY
    linarith only [h2]
  have h5 : |u*gapY p q b-v*gapX p q a| ≤ 98/100 := h4.symm ▸ ht
  have H := necessary hd he hp hq dis k f o h3 h5
  refine rounded_pair hd he H hi hj ?_ ?_
  · rw [h4]
    exact hr
  · rw [show p.normalY k f*a-p.normalX k f*b = -along u v q w by
      change v*a-u*b = _
      linarith only [h2]]
    exact hl

end

section
variable {a b : TileBox} {p q : Tile} {d e : Motion} {m r : ℝ} {i j g l : ℤ}

theorem wall_row (hd : d.Small m) (hp : p.Unit) (ha : a.Good p) (hr : r ≤ 5/2) (hr' : 0 ≤ r)
    (wall : ∀ z, closed (d.act p).pose 1 z → z.1^2+z.2^2 ≤ ρ^2)
    (s t : Bool) (h : p.cx s t ^2+p.cy s t ^2=(2*r)^2)
    (pass : wallPass a s t i j g = true) :
    -(400000000000*m^2 + 6*m) - 20000000000*(ρ^2-r^2) ≤ (i:ℝ)*d.dx+j*d.dy+g*d.s := by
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

theorem tilted_row (hd : d.Small m) (he : e.Small m) (hp : p.Unit) (hq : q.Unit)
    (ha : a.Good p) (hb : b.Good q) (dis : apart (d.act p).pose (e.act q).pose 1)
    (k f s t : Bool)
    (h : p.normalX k f*(q.cx s t-2*p.x)+p.normalY k f*(q.cy s t-2*p.y) = 1)
    (pass : tiltPass a b k f s t i j g l = true) :
    -(400000000000*m^2 + 6*m) ≤ (i:ℝ)*(e.dx-d.dx)+j*(e.dy-d.dy)+g*d.s+l*e.s := by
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

theorem parallel_row (hd : d.Small m) (he : e.Small m) (hp : p.Unit) (hq : q.Unit)
    (ha : a.Good p) (hb : b.Good q) (dis : apart (d.act p).pose (e.act q).pose 1)
    (k f : Bool) (w : ℤ) (hu : p.normalX k f = q.normalX k f)
    (hv : p.normalY k f = q.normalY k f)
    (hn : p.normalX k f*(q.x-p.x)+p.normalY k f*(q.y-p.y)=1)
    (pass : flatPass a b k f w i j g = true)
    (last : flatEnd a b k f w l = true ∨ e.s=0) :
    -(400000000000*m^2 + 6*m) ≤ (i:ℝ)*(e.dx-d.dx)+j*(e.dy-d.dy)+g*d.s+l*e.s := by
  simp only [flatPass,decide_eq_true_eq] at pass
  have u : scaled (a.nx k f) (p.normalX k f) := ha.nx k f
  have v : scaled (a.ny k f) (p.normalY k f) := ha.ny k f
  have x := lineBox_has u v ha w
  have y := lineBox_has u v hb w
  exact flat_row hd he hp hq dis k f w hu hv hn (x.strip pass.2.2.1) (y.strip pass.2.2.2.1)
    (u.twice.near pass.1) (v.twice.near pass.2.1) (x.near pass.2.2.2.2)
    (last.imp_left fun h => y.opp.near h)

end
end Deviation
end
end LocalEleven
