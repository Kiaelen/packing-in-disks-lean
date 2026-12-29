module
public import Variation
@[expose] public section
/-! ## Material points of a moving square -/
namespace LocalEleven
open ElevenRoot SquareGrid
noncomputable section
set_option maxHeartbeats 1800000

variable {m : ℝ} {d e : Motion} {p q : Tile} {a b : ℝ}

def Offset (q : Tile) (a b : ℝ) : Prop :=
  |q.u*a+q.v*b| ≤ 1 ∧ |q.u*b-q.v*a| ≤ 1

def point (q : Tile) (a b : ℝ) : Point := (q.x+a/2,q.y+b/2)

theorem Offset.closed (h : Offset q a b) : SquareGrid.closed q.pose 1 (point q a b) := by
  simp only [SquareGrid.closed,Tile.pose,point,X,Y,abs_le]
  obtain ⟨u,v⟩ := h
  constructor <;> constructor <;> linarith [abs_le.mp u,abs_le.mp v]

theorem Offset.move (h : Offset q a b) (he : e.Valid) :
    Offset (e.act q) (e.RX a b) (e.RY a b) := by
  have h1 : (e.act q).u*e.RX a b + (e.act q).v*e.RY a b = q.u*a+q.v*b := by
    simp only [Motion.act,Motion.RX,Motion.RY]
    linear_combination (q.u*a+q.v*b)*he.1
  have h2 : (e.act q).u*e.RY a b - (e.act q).v*e.RX a b = q.u*b-q.v*a := by
    simp only [Motion.act,Motion.RX,Motion.RY]
    linear_combination (q.u*b-q.v*a)*he.1
  unfold Offset
  rwa [h1,h2]

theorem Offset.small (h : Offset q a b) (hq : q.Unit) : |a| ≤ 2 ∧ |b| ≤ 2 := by
  have e : (q.u*a+q.v*b)^2 + (q.u*b-q.v*a)^2 = a^2+b^2 := by
    unfold Tile.Unit at hq
    linear_combination (a^2+b^2)*hq
  have h1 := pow_le_pow_left₀ (abs_nonneg _) h.1 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h.2 2
  rw [sq_abs] at h1 h2
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith [sq_nonneg a,sq_nonneg b]

theorem corner_offset (hp : p.Unit) (s t : Bool) :
    Offset p (sn s*p.u-sn t*p.v) (sn s*p.v+sn t*p.u) := by
  have h1 : p.u*(sn s*p.u-sn t*p.v)+p.v*(sn s*p.v+sn t*p.u)=sn s := by
    unfold Tile.Unit at hp
    linear_combination sn s*hp
  have h2 : p.u*(sn s*p.v+sn t*p.u)-p.v*(sn s*p.u-sn t*p.v)=sn t := by
    unfold Tile.Unit at hp
    linear_combination sn t*hp
  unfold Offset
  rw [h1,h2]
  cases s <;> cases t <;> norm_num [sn]

theorem from_projections (p : Tile) (k f : Bool) (z : Point)
    (h1 : |p.normalX k f*(2*(z.1-p.x)) + p.normalY k f*(2*(z.2-p.y))| < 1)
    (h2 : |p.normalX k f*(2*(z.2-p.y)) - p.normalY k f*(2*(z.1-p.x))| < 1) :
    inside p.pose 1 z := by
  simp only [inside,X,Y,Tile.pose,abs_lt]
  cases k <;> cases f <;>
    simp [Tile.normalX,Tile.normalY,sn,abs_lt] at h1 h2 <;>
    constructor <;> constructor <;> linarith

def gapX (p q : Tile) (a : ℝ) := 2*(q.x-p.x)+a
def gapY (p q : Tile) (b : ℝ) := 2*(q.y-p.y)+b

theorem must_separate (he : e.Small m) (hq : q.Unit)
    (dis : apart (d.act p).pose (e.act q).pose 1)
    (k f : Bool) (o : Offset q a b)
    (long : |projected d e (p.normalX k f) (p.normalY k f) (gapX p q a) (gapY p q b) a b| < 1)
    (lat : |d.RX (p.normalX k f) (p.normalY k f)*(gapY p q b+ey d e a b) -
       d.RY (p.normalX k f) (p.normalY k f)*(gapX p q a+ex d e a b)| < 1) : False := by
  let z := point (e.act q) (e.RX a b) (e.RY a b)
  have ex' : 2*(z.1-(d.act p).x) = gapX p q a+ex d e a b := by
    simp only [z,point,Motion.act,gapX,ex]; ring
  have ey' : 2*(z.2-(d.act p).y) = gapY p q b+ey d e a b := by
    simp only [z,point,Motion.act,gapY,ey]; ring
  apply closed_avoid (p:=(e.act q).pose) (q:=(d.act p).pose)
    (he.valid.act hq) (swap_apart dis) (o.move he.valid).closed
  apply from_projections (d.act p) k f z
  · rw [ex',ey',(d.axis p k f).1,(d.axis p k f).2]
    exact long
  · rw [ex',ey',(d.axis p k f).1,(d.axis p k f).2]
    exact lat

theorem gap_coords {u v x y : ℝ} (hu : u^2+v^2=1) (hx : u*x+v*y=1)
    (hy : |u*y-v*x| ≤ 98/100) : |x| ≤ 2 ∧ |y| ≤ 2 := by
  have e : (u*x+v*y)^2 + (u*y-v*x)^2 = x^2+y^2 := by
    linear_combination (x^2+y^2)*hu
  rw [hx] at e
  have hs := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at hs
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith [sq_nonneg x,sq_nonneg y]

theorem necessary (hd : d.Small m) (he : e.Small m) (hp : p.Unit) (hq : q.Unit)
    (dis : apart (d.act p).pose (e.act q).pose 1)
    (k f : Bool) (o : Offset q a b)
    (eq : p.normalX k f*gapX p q a + p.normalY k f*gapY p q b = 1)
    (strip : |p.normalX k f*gapY p q b - p.normalY k f*gapX p q a| ≤ 98/100) :
    -40*m^2 ≤ linearGap d e (p.normalX k f) (p.normalY k f) (gapX p q a) (gapY p q b) a b := by
  obtain ⟨hu,hv⟩ := unit_coords (axes_unit hp k f)
  obtain ⟨hx,hy⟩ := gap_coords (axes_unit hp k f) eq strip
  obtain ⟨ha,hb⟩ := o.small hq
  have tr := abs_lt.mp (transverse_close hd he hu hv hx hy ha hb)
  have lo := abs_lt.mp (projection_close hd he hu hv hx hy ha hb)
  have hi := abs_le.mp (projection_error hd he hu hv hx hy ha hb)
  have ss := abs_le.mp strip
  by_contra! hn
  apply must_separate he hq dis k f o
  · rw [abs_lt]
    constructor <;> linarith only [lo,hi,eq,hn]
  · rw [abs_lt]
    constructor <;> linarith only [tr,ss]

end
end LocalEleven
