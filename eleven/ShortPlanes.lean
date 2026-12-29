module
public import ShortInterp

@[expose] public section

/-! ## Trapezoids and affine angular potentials

Coordinates are in millionths of a side. The constant and coefficients
of a potential are in hundred-millionths of a radian.
-/
namespace ElevenPilot.Short
open Real Twelve Twelve.Three
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

structure Vertex where
  x : ℤ
  y : ℤ

structure Quad where
  a : Vertex
  b : Vertex
  c : Vertex
  d : Vertex

def Quad.Fits (P : Quad) (X Y : ℝ) : Prop :=
  ∀ a b c : ℝ,
    a*P.a.x+b*P.a.y ≤ c →
    a*P.b.x+b*P.b.y ≤ c →
    a*P.c.x+b*P.c.y ≤ c →
    a*P.d.x+b*P.d.y ≤ c →
    a*X+b*Y ≤ c

def Quad.peak (P : Quad) (f : Vertex → ℤ) :=
  max (max (f P.a) (f P.b)) (max (f P.c) (f P.d))

theorem Quad.Fits.bound {P : Quad} {X Y : ℝ} (h : P.Fits X Y)
    (f : ℝ → ℝ → ℝ) (g : Vertex → ℤ) (a b c : ℝ)
    (affine : ∀ x y, f x y = a*x+b*y+c)
    (cert : ∀ z : Vertex, f z.x z.y ≤ g z) :
    f X Y ≤ P.peak g := by
  have e (z : Vertex) (h : g z ≤ P.peak g) : a*z.x+b*z.y ≤ (P.peak g:ℝ)-c := by
    have u := cert z
    rw [affine] at u
    exact le_sub_iff_add_le.mpr (u.trans (Int.cast_le.mpr h))
  rw [affine]
  exact le_sub_iff_add_le.mp (h a b _ (e _ ((le_max_left _ _).trans (le_max_left _ _)))
    (e _ ((le_max_right _ _).trans (le_max_left _ _)))
    (e _ ((le_max_left _ _).trans (le_max_right _ _)))
    (e _ ((le_max_right _ _).trans (le_max_right _ _))))

def localX (q : Square) := 1000000*q.a
def localY (q : Square) := 1000000*q.b
def Enclosed (P : Quad) (q : Square) := P.Fits (localX q) (localY q)

structure Price where
  c : ℤ
  x : ℤ
  y : ℤ

def Price.raw (p : Price) (v : Vertex) := p.c*1000000+p.x*v.x+p.y*v.y
def Price.plane (p : Price) (X Y : ℝ) := (p.c:ℝ)*1000000+p.x*X+p.y*Y
def Price.rate (p : Price) (q : Square) := p.plane (localX q) (localY q) / 10^14
def Price.inv (p : Price) : Price := ⟨-p.c,-p.x,-p.y⟩

theorem Price.rate_inv (p : Price) (q : Square) : p.inv.rate q = -p.rate q := by
  unfold inv rate plane localX localY
  push_cast
  ring

theorem Price.plane_at (p : Price) (v : Vertex) : p.plane v.x v.y = p.raw v := by
  simp only [plane,raw]
  push_cast
  rfl

theorem Price.rate_bound {P : Quad} {q : Square} (h : Enclosed P q) (p : Price) :
    10^14*p.rate q ≤ P.peak p.raw := by
  have e := Quad.Fits.bound h p.plane p.raw p.x p.y ((p.c:ℝ)*1000000)
    (fun x y => by unfold plane; ring) (fun z => (p.plane_at z).le)
  unfold rate
  linarith only [e]

structure Axis where
  u : ℤ
  v : ℤ

def Axis.Cardinal (a : Axis) : Prop :=
  |(a.u:ℝ)|+|(a.v:ℝ)|=1

def sign (rev : Bool) : ℤ := if rev then -1 else 1
theorem sign_abs (rev : Bool) : |(sign rev:ℝ)|=1 := by cases rev <;> norm_num [sign]

def Axis.cross (a : Axis) (X Y : ℝ) := (a.v:ℝ)*X-a.u*Y
def Axis.dot (a : Axis) (X Y : ℝ) := (a.u:ℝ)*X+a.v*Y
def Axis.local (a : Axis) (q : Square) := a.dot (localX q) (localY q)
def Axis.blocked (a : Axis) (s : Bool) (q o : Square) (t : ℝ) : Prop :=
  500000*(1+|cos t|+|sin t|) ≤ a.local o*cos t+
    (sign s:ℝ)*a.cross (localX o) (localY o)*sin t-a.local q

def wide (q : Square) : Prop := |localX q| ≤ 2000000 ∧ |localY q| ≤ 2000000

private theorem abs_ax {u v X Y : ℝ} (h : |u|+|v|=1)
    (hx : |X| ≤ 2000000) (hy : |Y| ≤ 2000000) :
    |u*X+v*Y| ≤ 2000000 := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  linarith only [h,mul_le_mul_of_nonneg_left hx (abs_nonneg u),
    mul_le_mul_of_nonneg_left hy (abs_nonneg v)]

theorem Axis.control {a : Axis} {q : Square} (ha : a.Cardinal) (hq : wide q)
    (s c d : Bool) :
    |a.local q-(sign c:ℝ)*500000|+
      |(sign s:ℝ)*a.cross (localX q) (localY q)-(sign d:ℝ)*500000| ≤ 5000000 := by
  have h₁ : |a.local q| ≤ 2000000 := abs_ax ha hq.1 hq.2
  have h₂ : |a.cross (localX q) (localY q)| ≤ 2000000 := by
    unfold cross
    rw [sub_eq_add_neg,←neg_mul]
    exact abs_ax (by rw [abs_neg,add_comm]; exact ha) hq.1 hq.2
  have x := abs_sub (a.local q) ((sign c:ℝ)*500000)
  have y := abs_sub ((sign s:ℝ)*a.cross (localX q) (localY q)) ((sign d:ℝ)*500000)
  rw [abs_mul,sign_abs,abs_of_pos (by norm_num : (0:ℝ)<500000)] at x
  rw [abs_mul,sign_abs,abs_mul,sign_abs,abs_of_pos (by norm_num : (0:ℝ)<500000)] at y
  linarith only [x,y,h₁,h₂]

def east : Axis := ⟨1,0⟩
def west : Axis := ⟨-1,0⟩
def north : Axis := ⟨0,1⟩
def south : Axis := ⟨0,-1⟩

theorem split_sat {q o : Square} (h : ∀ z, q.inside z → ¬o.inside z) :
    let t := o.θ-q.θ
    east.blocked false q o t ∨ west.blocked false q o t ∨
    north.blocked false q o t ∨ south.blocked false q o t ∨
    east.blocked true o q t ∨ west.blocked true o q t ∨
    north.blocked true o q t ∨ south.blocked true o q t := by
  have e := sat h
  simp only [le_abs] at e
  intro t
  dsimp only [t,Axis.blocked,Axis.local,Axis.dot,Axis.cross,
    localX,localY,sign,east,west,north,south]
  norm_num
  rcases e with (e|e)|(e|e)|(e|e)|(e|e)
  · left; linarith only [e]
  · right; left; linarith only [e]
  · right; right; left; linarith only [e]
  · right; right; right; left; linarith only [e]
  · right; right; right; right; right; left; linarith only [e]
  · right; right; right; right; left; linarith only [e]
  · right; right; right; right; right; right; right; linarith only [e]
  · right; right; right; right; right; right; left; linarith only [e]

end
end ElevenPilot.Short
