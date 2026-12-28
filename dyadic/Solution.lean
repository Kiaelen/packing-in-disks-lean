module

public import Mathlib.Analysis.Real.Sqrt
public import GridCutoff
public import Eleven
public import Geometry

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

private theorem min_eq {n m w : ℕ} (hm : 0 < m) (hw : Minimum n m w) :
    w = W n m hm :=
  Nat.le_antisymm (hw.2 _ (W_admits n hm)) (W_min hm hw.1)

/-- Every dyadic level sandwiches the infimum and supplies an upper witness. -/
theorem dyadic (n k : ℕ) :
    ∃ w : ℕ, Minimum n (2^k) w ∧
      √(w:ℝ)/(2:ℝ)^(k+1) ≤ radius n ∧
      radius n ≤ √(w:ℝ)/((2:ℝ)^(k+1)-1) ∧
      UnitFeasible n (√(w:ℝ)/((2:ℝ)^(k+1)-1)) := by
  obtain ⟨w,hw,hmin,rest⟩ := all_dyadic_levels n k
  exact ⟨w,⟨hw,hmin⟩,rest⟩

/-- Halving the mesh can only increase the lower endpoint. -/
theorem monotone {n m w v : ℕ} (hm : 0 < m)
    (hw : Minimum n m w) (hv : Minimum n (2*m) v) :
    √(w:ℝ)/denom m ≤ √(v:ℝ)/denom (2*m) := by
  rw [min_eq hm hw, min_eq (show 0 < 2*m by omega) hv]
  exact monotone_grid n hm

/-- An a by b rectangle bounds both the optimum cost and all affordable labels. -/
theorem cutoff {n a b m w : ℕ} (hm : 0 < m) (ha : 0 < a) (hn : n ≤ a*b)
    (hw : Minimum n m w) :
    w ≤ m^2*(a^2+b^2) ∧
    ∀ g : Cell, cost m g ≤ w → g.x+m ≤ m*(a+b) ∧ g.y+m ≤ m*(a+b) := by
  rw [min_eq hm hw]
  exact ⟨rectangular_cutoff hm ha hn, bounded_labels hm ha hn⟩

/-- The absolute error of the grid lower bound tends to zero at least linearly. -/
theorem error_bound (n : ℕ) {h : ℝ} (hp : 0 < h) (hs : h < 1) :
    0 ≤ radius n - lower n h ∧ radius n - lower n h ≤ h*((n:ℝ)+1) := by
  exact gap_control n hp hs

/-- The full displayed six-parameter family fits in the indicated disk. -/
theorem ten_family (a b t u v w : ℝ)
    (ha : 1 ≤ a) (ha' : a ≤ (√17 - 1)/2) (hb : 1 ≤ b) (hb' : b ≤ (√17 - 1)/2)
    (ht : -((√17 - 1)/2) ≤ t) (htu : t+1 ≤ u) (huv : u+1 ≤ v)
    (hvw : v+1 ≤ w) (hw : w ≤ (√17 - 1)/2) :
    Packing (tenLayout a b t u v w) 1 (3/√2) := by
  have h := Ten.family a b t u v w ha ha' hb hb' ht htu huv hvw hw
  have he : Ten.centers a b t u v w = positions a b t u v w := by
    funext i
    fin_cases i <;> rfl
  rw [he] at h
  refine ⟨h.1, fun _ => by simp [valid, tenLayout], ?_, ?_⟩
  · intro i z hz
    apply h.2.1 i z
    simpa [Ten.closed, Ten.frame, closed, tenLayout, X, Y] using hz
  · intro i j ne z hi hj
    apply h.2.2 i j ne z
    · simpa [Ten.inside, Ten.frame, inside, tenLayout, X, Y] using hi
    · simpa [Ten.inside, Ten.frame, inside, tenLayout, X, Y] using hj

/-- A particular member gives an upper bound on the infimum for ten squares. -/
theorem ten_upper : radius 10 ≤ 3/√2 := by
  have hl : (3:ℝ)/2 ≤ (√17 - 1)/2 := Ten.facts.1
  exact radius_le ⟨_,ten_family 1 1 (-3/2) (-1/2) (1/2) (3/2)
    (by norm_num) (by linarith) (by norm_num) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) hl⟩

/-- Even the closed eleven tiles are disjoint at this exact rational radius. -/
theorem eleven_witness :
    ∃ f : Fin 11 → Pose, Packing f 1 (2.213866846133286448840043 : ℝ) ∧
      ∀ i j, i ≠ j → ∀ z, closed (f i) 1 z → ¬ closed (f j) 1 z := by
  exact ⟨Eleven.layout, Eleven.certified, Eleven.closed_disjoint⟩

/-- The larger rounded decimal is strictly above the infimum. -/
theorem eleven_upper : radius 11 < (2.213866846134 : ℝ) := by
  exact Eleven.strict_upper

end
end DiskSquares
