module

public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# Integer bounds for freely rotated squares in a disk

How close can the radius of a disk containing n unit squares be to a
prescribed value? The centers are continuous and the squares rotate
independently. At mesh h we keep rotations continuous and round the
centers in the individual frames of the squares. Nonnegative labels
suffice because the axes in each square can be turned by quarter turns.
Shrinking the squares to side 1-h gives an inner approximation. Dilation
then yields an actual packing at the upper endpoint. At mesh 1/(2m)
the squared cost is integral after rescaling. A rectangular comparison
bounds the labels independently of the choice of directions.

The two explicit constructions illustrate upper bounds in the original
continuous problem. Neither construction asserts optimality. The disk
is centered at the origin. All points of a closed tile must lie in it.
Only interiors must be disjoint, except for the stronger eleven-tile claim.
-/

namespace SquareGrid
noncomputable section
open Real

/-- Cartesian coordinates in the plane. -/
abbrev Point := ℝ × ℝ

/-- The axes are (u,v), (-v,u). The center has coordinates (a,b) in those axes. -/
structure Pose where
  u : ℝ
  v : ℝ
  a : ℝ
  b : ℝ

def valid (p : Pose) : Prop := p.u^2 + p.v^2 = 1
def X (p : Pose) (z : Point) : ℝ := p.u*z.1+p.v*z.2
def Y (p : Pose) (z : Point) : ℝ := p.u*z.2-p.v*z.1
def world (p : Pose) (x y : ℝ) : Point := (p.u*x-p.v*y, p.v*x+p.u*y)

def closed (p : Pose) (s : ℝ) (z : Point) : Prop :=
  |X p z - p.a| ≤ s/2 ∧ |Y p z - p.b| ≤ s/2

def inside (p : Pose) (s : ℝ) (z : Point) : Prop :=
  |X p z - p.a| < s/2 ∧ |Y p z - p.b| < s/2

def apart (p q : Pose) (s : ℝ) : Prop :=
  ∀ z, inside p s z → ¬ inside q s z

def Packing {n : ℕ} (f : Fin n → Pose) (s r : ℝ) : Prop :=
  0 ≤ r ∧ (∀ i, valid (f i)) ∧
  (∀ i z, closed (f i) s z → z.1^2 + z.2^2 ≤ r^2) ∧
  (∀ i j, i ≠ j → apart (f i) (f j) s)

def UnitFeasible (n : ℕ) (r : ℝ) : Prop := ∃ f : Fin n → Pose, Packing f 1 r

/-- The infimum is taken over all poses, without a grid restriction. -/
def radius (n : ℕ) : ℝ := sInf {r | UnitFeasible n r}

/-- The number of mesh intervals in a unit length. -/
def denom (m : ℕ) : ℝ := 2 * (m:ℝ)

/-- An oriented grid cell, with labels x and y and a real direction. -/
structure Cell where
  u : ℝ
  v : ℝ
  x : ℕ
  y : ℕ

def mid (p : ℕ) (h : ℝ) : ℝ := p*h+h/2

def core (h : ℝ) (g : Cell) : Pose :=
  ⟨g.u,g.v,mid g.x h,mid g.y h⟩

def GridFeasible (n : ℕ) (h r : ℝ) : Prop :=
  ∃ g : Fin n → Cell, Packing (fun i => core h (g i)) (1-h) r

def lower (n : ℕ) (h : ℝ) : ℝ := sInf {r | GridFeasible n h r}

def mesh (m : ℕ) : ℝ := 1 / denom m
def cost (m : ℕ) (g : Cell) : ℕ := (g.x+m)^2 + (g.y+m)^2

/-- The shrunken squares must be interior-disjoint and have cost at most w. -/
def Admits (n m w : ℕ) : Prop :=
  ∃ g : Fin n → Cell,
    (∀ i, valid (core (mesh m) (g i))) ∧
    (∀ i j, i ≠ j →
      apart (core (mesh m) (g i)) (core (mesh m) (g j)) (1-mesh m)) ∧
    ∀ i, cost m (g i) ≤ w

end
end SquareGrid

namespace DiskSquares
noncomputable section
open SquareGrid Real

/-- A least integer threshold for admissible cells with continuous directions. -/
def Minimum (n m w : ℕ) : Prop :=
  Admits n m w ∧ ∀ v, Admits n m v → w ≤ v

/-- Centers on three horizontal lines, in the order used for the witness. -/
def positions (a b t u v w : ℝ) (i : Fin 10) : Point :=
  if i.val = 0 then (-1, 1) else if i.val = 1 then (0, a) else
  if i.val = 2 then (1, 1) else if i.val = 3 then (t, 0) else
  if i.val = 4 then (u, 0) else if i.val = 5 then (v, 0) else
  if i.val = 6 then (w, 0) else if i.val = 7 then (-1, -1) else
  if i.val = 8 then (0, -b) else (1, -1)

/-- Place ten axis-parallel unit squares on three lines. -/
def tenLayout (a b t u v w : ℝ) (i : Fin 10) : Pose :=
  let c := positions a b t u v w i
  ⟨1, 0, c.1, c.2⟩

/-- Every dyadic level sandwiches the infimum and supplies an upper witness. -/
theorem dyadic (n k : ℕ) :
    ∃ w : ℕ, Minimum n (2^k) w ∧
      √(w:ℝ)/(2:ℝ)^(k+1) ≤ radius n ∧
      radius n ≤ √(w:ℝ)/((2:ℝ)^(k+1)-1) ∧
      UnitFeasible n (√(w:ℝ)/((2:ℝ)^(k+1)-1)) := by
  sorry

/-- Halving the mesh can only increase the lower endpoint. -/
theorem monotone {n m w v : ℕ} (hm : 0 < m)
    (hw : Minimum n m w) (hv : Minimum n (2*m) v) :
    √(w:ℝ)/denom m ≤ √(v:ℝ)/denom (2*m) := by
  sorry

/-- An a by b rectangle bounds both the optimum cost and all affordable labels. -/
theorem cutoff {n a b m w : ℕ} (hm : 0 < m) (ha : 0 < a) (hn : n ≤ a*b)
    (hw : Minimum n m w) :
    w ≤ m^2*(a^2+b^2) ∧
    ∀ g : Cell, cost m g ≤ w → g.x+m ≤ m*(a+b) ∧ g.y+m ≤ m*(a+b) := by
  sorry

/-- The absolute error of the grid lower bound tends to zero at least linearly. -/
theorem error_bound (n : ℕ) {h : ℝ} (hp : 0 < h) (hs : h < 1) :
    0 ≤ radius n - lower n h ∧ radius n - lower n h ≤ h*((n:ℝ)+1) := by
  sorry

/-- The full displayed six-parameter family fits in the indicated disk. -/
theorem ten_family (a b t u v w : ℝ)
    (ha : 1 ≤ a) (ha' : a ≤ (√17 - 1)/2) (hb : 1 ≤ b) (hb' : b ≤ (√17 - 1)/2)
    (ht : -((√17 - 1)/2) ≤ t) (htu : t+1 ≤ u) (huv : u+1 ≤ v)
    (hvw : v+1 ≤ w) (hw : w ≤ (√17 - 1)/2) :
    Packing (tenLayout a b t u v w) 1 (3/√2) := by
  sorry

/-- A particular member gives an upper bound on the infimum for ten squares. -/
theorem ten_upper : radius 10 ≤ 3/√2 := by
  sorry

/-- Even the closed eleven tiles are disjoint at this exact rational radius. -/
theorem eleven_witness :
    ∃ f : Fin 11 → Pose, Packing f 1 (2.213866846133286448840043 : ℝ) ∧
      ∀ i j, i ≠ j → ∀ z, closed (f i) 1 z → ¬ closed (f j) 1 z := by
  sorry

/-- The larger rounded decimal is strictly above the infimum. -/
theorem eleven_upper : radius 11 < (2.213866846134 : ℝ) := by
  sorry

end
end DiskSquares
