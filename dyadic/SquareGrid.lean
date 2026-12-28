module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Choose

@[expose] public section

/-!
Geometric grid bounds for arbitrary finite square packings.

The ambient plane has ordinary real coordinates. The frame of a pose has
oriented axes (u,v), (-v,u) and the center has coordinates (a,b) in that
frame. Validity, containment of all points, and disjointness of the open
interiors are part of Packing. Rotations are never discretized.
-/
namespace SquareGrid
noncomputable section
open Real

abbrev Point := ℝ × ℝ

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

lemma norm_frame {p : Pose} (hp : valid p) (z : Point) :
    X p z ^ 2 + Y p z ^ 2 = z.1^2 + z.2^2 := by
  calc
    _ = (p.u^2+p.v^2)*(z.1^2+z.2^2) := by unfold X Y; ring
    _ = _ := by rw [show p.u^2+p.v^2=1 from hp, one_mul]

lemma frame_world {p : Pose} (hp : valid p) (x y : ℝ) :
    X p (world p x y) = x ∧ Y p (world p x y) = y := by
  have hu : p.u^2+p.v^2 = 1 := hp
  constructor
  · calc
      _ = (p.u^2+p.v^2)*x := by simp only [X,world]; ring
      _ = _ := by rw [hu, one_mul]
  · calc
      _ = (p.u^2+p.v^2)*y := by simp only [Y,world]; ring
      _ = _ := by rw [hu, one_mul]

lemma world_frame {p : Pose} (hp : valid p) (z : Point) :
    world p (X p z) (Y p z) = z := by
  have hu : p.u^2+p.v^2 = 1 := hp
  apply Prod.ext
  · calc
      _ = (p.u^2+p.v^2)*z.1 := by simp only [X,Y,world]; ring
      _ = _ := by rw [hu, one_mul]
  · calc
      _ = (p.u^2+p.v^2)*z.2 := by simp only [X,Y,world]; ring
      _ = _ := by rw [hu, one_mul]

lemma contains_all {p : Pose} {s r : ℝ} (hp : valid p)
    (h : (|p.a|+s/2)^2 + (|p.b|+s/2)^2 ≤ r^2) :
    ∀ z, closed p s z → z.1^2 + z.2^2 ≤ r^2 := by
  have coord (x a : ℝ) (hd : |x-a| ≤ s/2) : x^2 ≤ (|a|+s/2)^2 := by
    have t := abs_add_le (x-a) a
    rw [sub_add_cancel] at t
    have b : |x| ≤ |a|+s/2 := by linarith
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) b 2
  intro z hz
  rw [← norm_frame hp z]
  exact (add_le_add (coord _ _ hz.1) (coord _ _ hz.2)).trans h

lemma upper_corner {p : Pose} {s r : ℝ} (hp : valid p) (hs : 0 ≤ s)
    (h : ∀ z, closed p s z → z.1^2 + z.2^2 ≤ r^2) :
    (p.a+s/2)^2 + (p.b+s/2)^2 ≤ r^2 := by
  let z := world p (p.a+s/2) (p.b+s/2)
  have e := frame_world hp (p.a+s/2) (p.b+s/2)
  have hz : closed p s z := by
    unfold z closed
    rw [e.1, e.2, add_sub_cancel_left, add_sub_cancel_left, abs_of_nonneg
      (show 0 ≤ s/2 from by linarith)]
    exact ⟨le_rfl,le_rfl⟩
  have b := h z hz
  rw [← norm_frame hp z] at b
  unfold z at b
  rwa [e.1,e.2] at b

/-- Replacing a tile by an included closed square with included open interior. -/
def Refines (p q : Pose) (s t : ℝ) : Prop :=
  (valid p → valid q) ∧
  (∀ z, closed q t z → closed p s z) ∧
  (∀ z, inside q t z → inside p s z)

lemma Refines.trans {p q v : Pose} {s t w : ℝ}
    (a : Refines p q s t) (b : Refines q v t w) : Refines p v s w :=
  ⟨fun h => b.1 (a.1 h),
   fun z h => a.2.1 z (b.2.1 z h), fun z h => a.2.2 z (b.2.2 z h)⟩

lemma replace_tiles {n : ℕ} {f g : Fin n → Pose} {s t r : ℝ}
    (h : Packing f s r) (incl : ∀ i, Refines (f i) (g i) s t) :
    Packing g t r := by
  refine ⟨h.1, fun i => (incl i).1 (h.2.1 i), ?_, ?_⟩
  · exact fun i z hz => h.2.2.1 i z ((incl i).2.1 z hz)
  · exact fun i j hij z hi hj =>
      h.2.2.2 i j hij z ((incl i).2.2 z hi) ((incl j).2.2 z hj)

private def turn (p : Pose) : Pose := ⟨-p.v,p.u,p.b,-p.a⟩

private lemma turn_refines (p : Pose) : Refines p (turn p) 1 1 := by
  have e1 (z : Point) : X (turn p) z = Y p z := by simp only [X,Y,turn]; ring
  have e2 (z : Point) : Y (turn p) z = -X p z := by simp only [X,Y,turn]; ring
  refine ⟨?_,?_,?_⟩
  · simp only [valid,turn,neg_sq,add_comm,imp_self]
  · intro z h
    have d : -X p z - -p.a = -(X p z - p.a) := by ring
    simp only [closed, e1, e2] at h
    change |Y p z - p.b| ≤ 1/2 ∧ |-X p z - -p.a| ≤ 1/2 at h
    rw [d,abs_neg] at h
    exact ⟨h.2,h.1⟩
  · intro z h
    have d : -X p z - -p.a = -(X p z - p.a) := by ring
    simp only [inside, e1, e2] at h
    change |Y p z - p.b| < 1/2 ∧ |-X p z - -p.a| < 1/2 at h
    rw [d,abs_neg] at h
    exact ⟨h.2,h.1⟩

private lemma first_quadrant (p : Pose) :
    ∃ q : Pose, 0 ≤ q.a ∧ 0 ≤ q.b ∧ Refines p q 1 1 := by
  have h1 := turn_refines p
  have h2 := h1.trans (turn_refines _)
  have h3 := h2.trans (turn_refines _)
  rcases le_total 0 p.a with ha|ha <;> rcases le_total 0 p.b with hb|hb
  · exact ⟨p,ha,hb,fun h => h,fun _ h => h,fun _ h => h⟩
  · exact ⟨_,by simp only [turn]; linarith,by simp only [turn]; linarith,h3⟩
  · exact ⟨_,hb,neg_nonneg.mpr ha,h1⟩
  · exact ⟨_,neg_nonneg.mpr ha,neg_nonneg.mpr hb,h2⟩

private lemma smaller (p : Pose) (a b s t : ℝ)
    (ha : |p.a-a| ≤ (s-t)/2) (hb : |p.b-b| ≤ (s-t)/2) :
    Refines p ⟨p.u,p.v,a,b⟩ s t := by
  rw [abs_le] at ha hb
  refine ⟨fun h => h,?_,?_⟩
  · intro z h
    change |X p z-a| ≤ t/2 ∧ |Y p z-b| ≤ t/2 at h
    simp only [closed, abs_le] at h ⊢
    constructor <;> constructor <;> linarith
  · intro z h
    change |X p z-a| < t/2 ∧ |Y p z-b| < t/2 at h
    simp only [inside, abs_lt] at h ⊢
    constructor <;> constructor <;> linarith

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

private lemma find_mid {x h : ℝ} (hx : 0 ≤ x) (hh : 0 < h) :
    |x - mid ⌊x/h⌋₊ h| ≤ h/2 := by
  have a := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hx hh.le))
  have b := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (x/h))
  unfold mid
  rw [abs_le]
  constructor <;> linarith

lemma unit_to_grid {n : ℕ} {h r : ℝ} (hh : 0 < h) (f : UnitFeasible n r) :
    GridFeasible n h r := by
  obtain ⟨p,hp⟩ := f
  choose q h1 h2 h3 using fun i => first_quadrant (p i)
  let g : Fin n → Cell := fun i =>
    ⟨(q i).u,(q i).v,⌊(q i).a/h⌋₊,⌊(q i).b/h⌋₊⟩
  refine ⟨g,replace_tiles hp (fun i => (h3 i).trans ?_)⟩
  exact smaller (q i) _ _ 1 (1-h) (by simpa using find_mid (h1 i) hh)
    (by simpa using find_mid (h2 i) hh)

private lemma parent_mid (p : ℕ) (h : ℝ) (hh : 0 ≤ h) :
    |mid p (h/2)-mid (p/2) h| ≤ ((1-h/2)-(1-h))/2 := by
  have a : 2*((p/2 : ℕ):ℝ) ≤ (p:ℝ) := by exact_mod_cast (show 2*(p/2) ≤ p by omega)
  have b : (p:ℝ) ≤ 2*((p/2 : ℕ):ℝ)+1 := by
    exact_mod_cast (show p ≤ 2*(p/2)+1 by omega)
  unfold mid
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_right a hh, mul_le_mul_of_nonneg_right b hh]

theorem fine_to_coarse {n : ℕ} {h r : ℝ} (hh : 0 ≤ h) (f : GridFeasible n (h/2) r) :
    GridFeasible n h r := by
  obtain ⟨g,hg⟩ := f
  let parent : Fin n → Cell := fun i =>
    ⟨(g i).u,(g i).v,(g i).x/2,(g i).y/2⟩
  refine ⟨parent,replace_tiles hg ?_⟩
  intro i
  exact smaller (core (h/2) (g i)) _ _ _ _
    (parent_mid (g i).x h hh) (parent_mid (g i).y h hh)

end
end SquareGrid
