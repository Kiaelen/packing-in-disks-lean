module
/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

`Square`, `Circle` and `Packing` are copied word for word from Formal Conjectures
(google-deepmind/formal-conjectures, FormalConjectures/Wikipedia/SquarePacking.lean,
commit d4399c9755950c03b62b547218037120d8d73865). The other shapes were added by
Packing Arena on the same model.
-/
public import Solution

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

open scoped NNReal

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace SquarePacking

/--
A square of a particular side length as a subset of the Euclidean plane.
Not including border, so that squares that touch at the border are disjoint,
but a square internal to another shape is a subset of that shape.
-/
def Square (side : ℝ) : Set ℝ² :=
  {p : ℝ² | 0 < p 0 ∧ p 0 < side ∧ 0 < p 1 ∧ p 1 < side}

/--
A circle of a particular radius as a subset of the Euclidean plane.
The radius is a nonnegative real, so that `Circle r` is always the disc of radius $r$.
Not including border, so that circles that touch at the border are disjoint,
but a circle internal to another shape is a subset of that shape.
-/
def Circle (r : ℝ≥0) : Set ℝ² :=
  {p : ℝ² | p 0 ^ 2 + p 1 ^ 2 < (r : ℝ) ^ 2}

/--
A structure representing a packing of `n` isometric embeddings
of a set `s` inside a (presumably larger) set `S`.
-/
structure Packing (n : ℕ) (s : Set ℝ²) (S : Set ℝ²) where
  /-- The isometric equivalences
  that represent the transformations of the base shape to their locations in the packing. -/
  embeddings : Fin n → (ℝ² ≃ᵢ ℝ²)
  /-- The images of the embeddings are pairwise disjoint -/
  disjoint : Pairwise fun i j => Disjoint (embeddings i '' s) (embeddings j '' s)
  /-- The images of the embeddings are all inside the larger set `S` -/
  inside : ∀ i : Fin n, embeddings i '' s ⊆ S

end SquarePacking

/-! Transport of reflection-symmetric planar regions through arbitrary Euclidean
isometries and equivalence of open and closed disk constraints. -/
namespace Packing11
noncomputable section
open Set Real Filter
open scoped Topology NNReal

abbrev Plane := EuclideanSpace ℝ (Fin 2)
def vec (x y : ℝ) : Plane := !₂[x,y]
def coord (p : Plane) : ℝ × ℝ := (p 0, p 1)
def hor (a : ℝ) (z : ℝ × ℝ) := z.1 * cos a + z.2 * sin a
def ver (a : ℝ) (z : ℝ × ℝ) := z.2 * cos a - z.1 * sin a

def region (P : ℝ → ℝ → Prop) (c : ℝ × ℝ) (a : ℝ) : Set (ℝ × ℝ) :=
  {z | P (hor a (z-c)) (ver a (z-c))}

lemma vec_zero (x y : ℝ) : vec x y 0 = x := rfl
lemma vec_one (x y : ℝ) : vec x y 1 = y := rfl
lemma coord_vec (z : ℝ × ℝ) : coord (vec z.1 z.2) = z := rfl

lemma point_ext {p q : Plane} (h : p 0 = q 0) (k : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h
  · exact k

lemma dist_sq (p q : Plane) :
    dist p q ^ 2 = (p 0 - q 0)^2 + (p 1 - q 1)^2 := by
  simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

lemma preserved (e : Plane ≃ᵢ Plane) (p q : Plane) :
    (e p 0 - e q 0)^2 + (e p 1 - e q 1)^2 = (p 0 - q 0)^2 + (p 1 - q 1)^2 := by
  rw [← dist_sq, ← dist_sq, e.dist_eq]

lemma direction {x y : ℝ} (h : x^2+y^2=1) : ∃ a : ℝ, cos a = x ∧ sin a = y := by
  have hx := Real.cos_arccos (x:=x) (by nlinarith [sq_nonneg y]) (by nlinarith [sq_nonneg y])
  have hy : sin (arccos x) = |y| := by
    rw [Real.sin_arccos, show 1-x^2=y^2 by linarith, Real.sqrt_sq_eq_abs]
  rcases le_total 0 y with h'|h'
  · exact ⟨arccos x, hx, hy.trans (abs_of_nonneg h')⟩
  · exact ⟨-arccos x, by rw [cos_neg,hx], by rw [sin_neg,hy,abs_of_nonpos h',neg_neg]⟩

lemma frame_sq (a : ℝ) (z : ℝ × ℝ) :
    hor a z ^ 2 + ver a z ^ 2 = z.1^2+z.2^2 := by
  unfold hor ver
  linear_combination (z.1^2+z.2^2) * Real.sin_sq_add_cos_sq a

/-- Two distance comparisons determine one coordinate and the magnitude
of the other, even if the isometry reverses orientation. -/
lemma axis_coords (e : Plane ≃ᵢ Plane) (o : Plane) :
    ∃ a : ℝ, ∀ p : Plane, hor a (coord (e p) - coord (e o)) = p 0-o 0 ∧
      (ver a (coord (e p) - coord (e o)))^2 = (p 1-o 1)^2 := by
  let w := vec (o 0+1) (o 1)
  have h : (e w 0-e o 0)^2 + (e w 1-e o 1)^2 = 1 := by
    rw [preserved]
    dsimp only [w,vec_zero,vec_one]
    ring
  obtain ⟨a,hc,hs⟩ := direction h
  refine ⟨a, fun p => ?_⟩
  have hp := preserved e p o
  have hw : (e p 0-e w 0)^2 + (e p 1-e w 1)^2 =
      (p 0-(o 0+1))^2+(p 1-o 1)^2 := preserved e p w
  have hx : hor a (coord (e p) - coord (e o)) = p 0-o 0 := by
    simp only [hor, coord, Prod.fst_sub, Prod.snd_sub, hc, hs]
    linear_combination (hp - hw + h)/2
  refine ⟨hx, ?_⟩
  have hk := frame_sq a (coord (e p) - coord (e o))
  rw [hx] at hk
  simp only [coord, Prod.fst_sub, Prod.snd_sub] at hk ⊢
  linarith only [hp,hk]

lemma region_image_iff {s : Set Plane} {P : ℝ → ℝ → Prop} (o : Plane)
    (hbase : ∀ p, p ∈ s ↔ P (p 0 - o 0) (p 1 - o 1))
    (hsym : ∀ x y, P x y ↔ P x (-y)) (e : Plane ≃ᵢ Plane) :
    ∃ c a, ∀ z : Plane, z ∈ e '' s ↔ coord z ∈ region P c a := by
  obtain ⟨a,ha⟩ := axis_coords e o
  refine ⟨coord (e o), a, fun z => ?_⟩
  have hb (p : Plane) : p ∈ s ↔ coord (e p) ∈ region P (coord (e o)) a := by
    obtain ⟨hx,hy⟩ := ha p
    rw [hbase, region, mem_ofPred_eq, hx]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with h|h
    · rw [h]
    · rw [h]
      exact hsym _ _
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact (hb p).mp hp
  · intro hz
    exact ⟨e.symm z, (hb _).mpr (by rwa [e.apply_symm_apply]), e.apply_symm_apply z⟩

def strict (x y : ℝ) := |x| < 1/2 ∧ |y| < 1/2

lemma base (p : Plane) :
    p ∈ SquarePacking.Square 1 ↔ strict (p 0 - vec (1/2) (1/2) 0) (p 1 - vec (1/2) (1/2) 1) := by
  simp only [SquarePacking.Square, Set.mem_ofPred_eq, strict, vec_zero, vec_one, abs_lt]
  constructor
  · rintro ⟨h0,h1,h2,h3⟩
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · rintro ⟨⟨h0,h1⟩,h2,h3⟩
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩


open SquareGrid

def tile (c : Point) (a : ℝ) : Pose := ⟨cos a,sin a,hor a c,ver a c⟩

lemma tile_in (c z : Point) (a : ℝ) :
    inside (tile c a) 1 z ↔ z ∈ region strict c a := by
  have hx : X (tile c a) z - (tile c a).a = hor a (z-c) := by
    simp only [X,tile,hor,Prod.fst_sub,Prod.snd_sub]
    ring
  have hy : Y (tile c a) z - (tile c a).b = ver a (z-c) := by
    simp only [Y,tile,ver,Prod.fst_sub,Prod.snd_sub]
    ring
  rw [inside,hx,hy,region,mem_ofPred_eq,strict]

/-- Every arena packing yields a unit packing in the unrestricted frame
model. The closed wall condition follows by continuity from interior points. -/
theorem feasible {r : ℝ≥0} {n : ℕ}
    (Q : SquarePacking.Packing n (SquarePacking.Square 1) (SquarePacking.Circle r)) :
    UnitFeasible n (r : ℝ) := by
  have symm (x y : ℝ) : strict x y ↔ strict x (-y) := by simp only [strict,abs_neg]
  choose c a ha using fun i => region_image_iff _ base symm (Q.embeddings i)
  have validTile (i) : valid (tile (c i) (a i)) := cos_sq_add_sin_sq _
  have mem (i) (z : Point) (hz : inside (tile (c i) (a i)) 1 z) :
      vec z.1 z.2 ∈ Q.embeddings i '' SquarePacking.Square 1 :=
    (ha i _).mpr ((tile_in _ _ _).mp hz)
  refine ⟨fun i => tile (c i) (a i),r.val_nonneg,validTile,?_,?_⟩
  · intro i
    apply ElevenRoot.extend_wall (validTile i)
    intro z hz
    exact le_of_lt (show z.1^2+z.2^2 < (r:ℝ)^2 from Q.inside i (mem i z hz))
  · intro i j hij z hi hj
    exact Set.disjoint_left.mp (Q.disjoint hij) (mem i z hi) (mem j z hj)

/-! Recover the open-disk packing, including tangencies, from the pose model. -/

def place (p : Pose) (z : Plane) : Plane :=
  let t := world p (p.a + (z 0 - 1/2)) (p.b + (z 1 - 1/2))
  vec t.1 t.2

def undo (p : Pose) (z : Plane) : Plane :=
  vec (X p (coord z) - p.a + 1/2) (Y p (coord z) - p.b + 1/2)

lemma place_coord (p : Pose) (z : Plane) :
    coord (place p z) = world p (p.a + (z 0 - 1/2)) (p.b + (z 1 - 1/2)) := rfl

lemma undo_place {p : Pose} (hp : valid p) (z : Plane) : undo p (place p z) = z := by
  have e := frame_world hp (p.a + (z 0 - 1/2)) (p.b + (z 1 - 1/2))
  apply point_ext <;> simp only [undo, vec_zero, vec_one, place_coord, e.1, e.2] <;> ring

lemma place_undo {p : Pose} (hp : valid p) (z : Plane) : place p (undo p z) = z := by
  have h : coord (place p (undo p z)) = coord z := by
    rw [place_coord]
    simp only [undo, vec_zero, vec_one, add_sub_cancel_right, add_sub_cancel, world_frame hp]
  exact point_ext (congrArg Prod.fst h) (congrArg Prod.snd h)

lemma place_dist {p : Pose} (hp : valid p) (x y : Plane) :
    dist (place p x) (place p y) = dist x y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_sq, dist_sq]
  simp only [place, world, vec_zero, vec_one]
  have hv : p.u^2+p.v^2=1 := hp
  linear_combination ((x 0 - y 0)^2 + (x 1 - y 1)^2) * hv

def embedding (p : Pose) (hp : valid p) : Plane ≃ᵢ Plane where
  toFun := place p
  invFun := undo p
  left_inv := undo_place hp
  right_inv := place_undo hp
  isometry_toFun := Isometry.of_dist_eq (place_dist hp)

lemma interior_of_image {p : Pose} (hp : valid p) {z : Plane}
    (hz : z ∈ embedding p hp '' SquarePacking.Square 1) : inside p 1 (coord z) := by
  obtain ⟨x,hx,rfl⟩ := hz
  change inside p 1 (coord (place p x))
  have e := frame_world hp (p.a + (x 0 - 1/2)) (p.b + (x 1 - 1/2))
  rw [inside, place_coord, e.1, e.2, add_sub_cancel_left, add_sub_cancel_left]
  exact (base x).mp hx

/-- An interior point is strictly closer to the origin than a point on one
of the two vertical sides of the same square, in the square's own frame. -/
lemma strict_wall {p : Pose} (hp : valid p) {r : ℝ}
    (h : ∀ z, closed p 1 z → z.1^2 + z.2^2 ≤ r^2) {z : Point}
    (hz : inside p 1 z) : z.1^2 + z.2^2 < r^2 := by
  obtain ⟨hl,hu⟩ := abs_lt.mp hz.1
  have more : ∃ x : ℝ, |x-p.a| ≤ 1/2 ∧ X p z ^ 2 < x^2 := by
    rcases le_total 0 (X p z) with h0|h0
    · have hx : X p z < p.a + 1/2 := by linarith
      refine ⟨p.a+1/2, abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
      exact pow_lt_pow_left₀ hx h0 (by decide)
    · have hx : -(X p z) < -(p.a - 1/2) := by linarith
      refine ⟨p.a-1/2, abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
      simpa only [neg_sq] using pow_lt_pow_left₀ hx (neg_nonneg.mpr h0) (show 2 ≠ 0 by decide)
  obtain ⟨x,hx,hmore⟩ := more
  have w := frame_world hp x (Y p z)
  have hclosed : closed p 1 (world p x (Y p z)) := by
    rw [closed, w.1, w.2]
    exact ⟨hx, hz.2.le⟩
  have hw := h _ hclosed
  rw [← norm_frame hp, w.1, w.2] at hw
  rw [← norm_frame hp]
  exact lt_of_lt_of_le (add_lt_add_left hmore _) hw

theorem equivalent {n : ℕ} {r : ℝ≥0} :
    Nonempty (SquarePacking.Packing n (SquarePacking.Square 1) (SquarePacking.Circle r)) ↔
      UnitFeasible n (r : ℝ) := by
  constructor
  · exact fun ⟨Q⟩ => feasible Q
  · rintro ⟨f,_,hv,hw,hd⟩
    refine ⟨⟨fun i => embedding (f i) (hv i), ?_, ?_⟩⟩
    · intro i j hij
      apply Set.disjoint_left.mpr
      intro z hi hj
      exact hd i j hij (coord z) (interior_of_image (hv i) hi) (interior_of_image (hv j) hj)
    · intro i z hz
      exact strict_wall (hv i) (hw i) (interior_of_image (hv i) hz)

theorem least {n : ℕ} {R : ℝ} (hR : 0 < R)
    (hm : IsLeast {r : ℝ | UnitFeasible n r} R) :
    IsLeast {s : ℝ | Nonempty (SquarePacking.Packing n (SquarePacking.Square 1)
      (SquarePacking.Circle (Real.toNNReal s)))} R := by
  constructor
  · apply equivalent.mpr
    rw [Real.coe_toNNReal _ hR.le]
    exact hm.1
  · intro s hs
    have h := hm.2 (equivalent.mp hs)
    rcases le_total 0 s with h0|h0
    · rwa [Real.coe_toNNReal _ h0] at h
    · rw [Real.toNNReal_of_nonpos h0, NNReal.coe_zero] at h
      exact (not_lt_of_ge h hR).elim

end
end Packing11

namespace SquarePacking

/-- The exact, attained minimum for open unit squares moved by arbitrary isometries. -/
theorem squincir_11_least :
    IsLeast {s : ℝ | Nonempty (Packing 11 (Square 1) (Circle (Real.toNNReal s)))}
      (SquareGrid.radius 11) :=
  Packing11.least (lt_trans (by norm_num) ElevenDisk.minimum.2.1) ElevenDisk.minimum.1

/-- The arena minimum is specified by the same isolated real algebraic root. -/
theorem squincir_11_exact (r : ℝ) :
    IsLeast {s : ℝ | Nonempty (Packing 11 (Square 1) (Circle (Real.toNNReal s)))} r ↔
      ∃ t : Quadratic.Vec 26, ElevenRoot.Enclosed t ∧ ElevenRoot.Contacts t ∧ t 25 = r := by
  rw [← ElevenDisk.exact_radius r]
  constructor
  · intro h
    rw [h.unique squincir_11_least]
    exact ElevenDisk.minimum.1
  · intro h
    rw [h.unique ElevenDisk.minimum.1]
    exact squincir_11_least

/-- The decimal is a strict truncation of the minimum. -/
theorem squincir_11_lower_bound :
    2.213866846133286448840042886874505350034675067281832371153615 ∈ lowerBounds
      {s : ℝ | Nonempty (Packing 11 (Square 1) (Circle (Real.toNNReal s)))} := by
  intro s hs
  exact ElevenDisk.minimum.2.1.le.trans (squincir_11_least.2 hs)

end SquarePacking
