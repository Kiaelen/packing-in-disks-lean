module
public import ElevenArc
public import ElevenOrderData
public import ElevenSeparation

@[expose] public section

/-!
# A support inequality for the outer endpoint

Use coordinates scaled by 10000. Translate the origin by the quarter-turn
of a multiple of the test-circle endpoint. Clamping both coordinates to
the outer square gives a closest point. Near tangencies one component of
the clamped difference vanishes and the disk inequality applies directly.
-/
namespace ElevenPilot.EndpointDual
open Real
noncomputable section
set_option maxHeartbeats 1800000

structure Sample where
  a : ℝ
  b : ℝ
  x : ℝ
  y : ℝ
  l : ℝ
  d : ℝ

structure Valid (v : Sample) : Prop where
  lo : 7070 ≤ v.a
  hi : v.a ≤ 16570
  bl : -10700 ≤ v.b
  bx : |v.b| ≤ v.a
  radial : 10000^2 ≤ v.a^2+v.b^2
  wall : (v.a+5000)^2+(|v.b|+5000)^2 ≤ 22140^2
  xx : 0 ≤ v.x
  circle : v.x^2+v.y^2=13330^2
  localY : |v.y-v.b| ≤ 5000
  ll : 0 ≤ v.l
  lu : v.l ≤ 15000
  dl : 0 ≤ v.d
  ident : (v.d+10000*(10000+v.l))^2=22140^2*(10000^2+v.l^2)

def Contact (v : Sample) (m : ℕ) : Prop :=
  if m=0 then v.y=v.b+5000
  else if m=1 then v.x=v.a-5000 ∧ 0≤v.y
  else v.x=v.a+5000 ∧ v.b≤0

def vx (v : Sample) := 10000*v.a-v.l*v.y
def vy (v : Sample) := 10000*v.b+v.l*v.x
def clip (x : ℝ) := max 0 (|x|-50000000)
def Goal (v : Sample) := clip (vx v)^2+clip (vy v)^2 ≤ v.d^2

theorem cauchy2 {x y u v z : ℝ} (hz : 0 ≤ z)
    (h : (x^2+y^2)*(u^2+v^2) ≤ z^2) :
    x*u+y*v ≤ z := by
  have e : (x*u+y*v)^2+(x*v-y*u)^2=(x^2+y^2)*(u^2+v^2) := by ring
  by_contra! bad
  nlinarith only [e,h,sq_nonneg (x*v-y*u),hz,bad]

variable {v : Sample}

private theorem tangent (hv : Valid v) (m : ℕ) (hm : Contact v m) :
    (m=0 → vx v - 50000000 ≤ v.d) ∧ (m=1 → vy v - 50000000 ≤ v.d) := by
  have h₁ : (v.a+5000)^2+(v.b+5000)^2 ≤ 22140^2 := by
    nlinarith only [hv.wall,sq_abs v.b,le_abs_self v.b]
  have h₂ : (v.a+5000)^2+(5000-v.b)^2 ≤ 22140^2 := by
    nlinarith only [hv.wall,sq_abs v.b,neg_le_abs v.b]
  have hp : 0 ≤ v.d+10000*(10000+v.l) := by linarith only [hv.ll,hv.dl]
  constructor
  · rintro rfl
    change v.y=v.b+5000 at hm
    have h : ((v.a+5000)^2+(5000-v.b)^2)*(10000^2+v.l^2) ≤ (v.d+10000*(10000+v.l))^2 :=
      hv.ident.symm ▸ (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ 10000^2+v.l^2))
    unfold vx
    rw [hm]
    linarith only [cauchy2 hp h]
  · rintro rfl
    change v.x=v.a-5000 ∧ 0≤v.y at hm
    have h : ((v.a+5000)^2+(v.b+5000)^2)*(v.l^2+10000^2) ≤ (v.d+10000*(10000+v.l))^2 := by
      rw [hv.ident,add_comm (v.l^2)]
      exact mul_le_mul_of_nonneg_right h₁ (by positivity)
    unfold vy
    rw [hm.1]
    linarith only [cauchy2 hp h]

structure Bounds where
  al : ℤ
  au : ℤ
  bl : ℤ
  bu : ℤ
  xl : ℤ
  xu : ℤ
  yl : ℤ
  yu : ℤ
  p : ℤ
  q : ℤ

structure Fits (v : Sample) (z : Bounds) : Prop where
  a : (z.al:ℝ) ≤ v.a ∧ v.a ≤ z.au
  b : (z.bl:ℝ) ≤ v.b ∧ v.b ≤ z.bu
  x : (z.xl:ℝ) ≤ v.x ∧ v.x ≤ z.xu
  y : (z.yl:ℝ) ≤ v.y ∧ v.y ≤ z.yu
  l : (z.p:ℝ) ≤ v.l ∧ v.l ≤ z.q
  p : 0 ≤ z.p

def xp (z : Bounds) := 10000*(z.au-5000)-min (z.p*z.yl) (z.q*z.yl)
def xn (z : Bounds) := max (z.p*z.yu) (z.q*z.yu)-10000*(z.al+5000)
def yp (z : Bounds) := 10000*(z.bu-5000)+z.q*z.xu
def yn (z : Bounds) := -10000*(z.bl+5000)-z.p*z.xl
def xx (z : Bounds) := max 0 (max (xp z) (xn z))
def yy (z : Bounds) := max 0 (max (yp z) (yn z))

def test (m : ℕ) (z : Bounds) (D : ℤ) : Bool :=
  decide ((m=0 ∧ xn z≤0 ∧ yy z≤0) ∨ (m=1 ∧ yn z≤0 ∧ xx z≤0) ∨
    (0≤D ∧ (D+10000*(10000+z.q))^2 ≤ 22140^2*(10000^2+z.p^2) ∧
      xx z ^ 2 + yy z ^ 2 ≤ D^2))

variable {z : Bounds}

private theorem clip_upper {x u : ℝ} (h : 0≤u) (h₁ : x-50000000 ≤ u)
    (h₂ : -x-50000000 ≤ u) : clip x ≤ u := by
  refine max_le h (sub_le_iff_le_add.mpr (abs_le.mpr ?_))
  constructor <;> linarith only [h₁,h₂]

private theorem components (hv : Valid v) (f : Fits v z) :
    vx v-50000000 ≤ xp z ∧ -vx v-50000000 ≤ xn z ∧
    vy v-50000000 ≤ yp z ∧ -vy v-50000000 ≤ yn z := by
  have py : (min (z.p*z.yl) (z.q*z.yl) : ℤ) ≤ v.l*v.y := by
    push_cast
    apply le_trans _ (mul_le_mul_of_nonneg_left f.y.1 hv.ll)
    rcases le_total 0 (z.yl:ℝ) with h|h
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right f.l.1 h)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right f.l.2 h)
  have qy : v.l*v.y ≤ (max (z.p*z.yu) (z.q*z.yu) : ℤ) := by
    push_cast
    apply le_trans (mul_le_mul_of_nonneg_left f.y.2 hv.ll)
    rcases le_total 0 (z.yu:ℝ) with h|h
    · exact (mul_le_mul_of_nonneg_right f.l.2 h).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_right f.l.1 h).trans (le_max_left _ _)
  have qx := mul_le_mul f.l.2 f.x.2 hv.xx (hv.ll.trans f.l.2)
  have pxx := (mul_le_mul_of_nonneg_left f.x.1
    (Int.cast_nonneg (R:=ℝ) f.p)).trans (mul_le_mul_of_nonneg_right f.l.1 hv.xx)
  unfold vx vy xp xn yp yn
  push_cast at py qy ⊢
  exact ⟨by linarith only [py,f.a],by linarith only [qy,f.a],
    by linarith only [qx,f.b],by linarith only [pxx,f.b]⟩

theorem test_sound {m : ℕ} {D : ℤ} (hv : Valid v) (hm : Contact v m)
    (f : Fits v z) (h : test m z D=true) : Goal v := by
  obtain ⟨a,b,c,d⟩ := components hv f
  have x : clip (vx v) ≤ xx z := by
    unfold xx
    push_cast
    exact clip_upper (le_max_left _ _) (a.trans ((le_max_left _ _).trans (le_max_right _ _)))
      (b.trans ((le_max_right _ _).trans (le_max_right _ _)))
  have y : clip (vy v) ≤ yy z := by
    unfold yy
    push_cast
    exact clip_upper (le_max_left _ _) (c.trans ((le_max_left _ _).trans (le_max_right _ _)))
      (d.trans ((le_max_right _ _).trans (le_max_right _ _)))
  have xx0 : 0≤clip (vx v) := le_max_left _ _
  have yy0 : 0≤clip (vy v) := le_max_left _ _
  have h := of_decide_eq_true h
  unfold Goal
  rcases h with ⟨r,g,w⟩|⟨r,g,w⟩|⟨n,g,j⟩
  · have ex := Int.cast_nonpos (R:=ℝ) |>.mpr g
    have ey := Int.cast_nonpos (R:=ℝ) |>.mpr w
    have ax := clip_upper hv.dl ((tangent hv m hm).1 r) (b.trans (ex.trans hv.dl))
    rw [le_antisymm (y.trans ey) yy0,zero_pow (by decide : 2 ≠ 0),add_zero]
    exact pow_le_pow_left₀ xx0 ax 2
  · have ey := Int.cast_nonpos (R:=ℝ) |>.mpr g
    have ex := Int.cast_nonpos (R:=ℝ) |>.mpr w
    have ay := clip_upper hv.dl ((tangent hv m hm).2 r) (d.trans (ey.trans hv.dl))
    rw [le_antisymm (x.trans ex) xx0,zero_pow (by decide : 2 ≠ 0),zero_add]
    exact pow_le_pow_left₀ yy0 ay 2
  · have h1 := Int.cast_le (R:=ℝ) |>.mpr g
    have h2 := Int.cast_le (R:=ℝ) |>.mpr j
    have pn := Int.cast_nonneg (R:=ℝ) f.p
    have dn := Int.cast_nonneg (R:=ℝ) n
    push_cast at h1 h2
    have de : (D:ℝ) ≤ v.d := by
      by_contra! bad
      have hi : v.d+10000*(10000+v.l) < D+10000*(10000+(z.q:ℝ)) := by linarith only [bad,f.l]
      have hl : 0 ≤ v.d+10000*(10000+v.l) := by linarith only [hv.dl,hv.ll]
      nlinarith only [hi,hl,h1,hv.ident,pow_le_pow_left₀ pn f.l.1 2]
    linarith only [h2,pow_le_pow_left₀ dn de 2,pow_le_pow_left₀ xx0 x 2,pow_le_pow_left₀ yy0 y 2]

end
end ElevenPilot.EndpointDual
