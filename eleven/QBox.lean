module
public import QGeo
@[expose] public section

/-! ## Integer interval tests for noncontacting corners and edges
An interval stores raw integer endpoints. Scaling by the common positive
factor D is tracked in the proofs. No divisions or rounding occur. -/
namespace ElevenRoot
open Quadratic
set_option maxHeartbeats 1200000

structure Box where
  l : ℤ
  r : ℤ

namespace Box

def Has (a : Box) (x : ℝ) : Prop := (a.l:ℝ) ≤ x ∧ x ≤ a.r
def plus (a b : Box) : Box := ⟨a.l+b.l,a.r+b.r⟩
def minus (a b : Box) : Box := ⟨a.l-b.r,a.r-b.l⟩
def opp (a : Box) : Box := ⟨-a.r,-a.l⟩
def orient (a : Box) (s : Bool) : Box := if s then a else opp a
def twice (a : Box) : Box := ⟨2*a.l,2*a.r⟩
def times (a b : Box) : Box :=
  ⟨min (min (a.l*b.l) (a.l*b.r)) (min (a.r*b.l) (a.r*b.r)),
   max (max (a.l*b.l) (a.l*b.r)) (max (a.r*b.l) (a.r*b.r))⟩

variable {a b : Box} {x y : ℝ}
theorem Has.plus (ha : a.Has x) (hb : b.Has y) : (a.plus b).Has (x+y) := by
  simp only [Has,Box.plus,Int.cast_add]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩
theorem Has.minus (ha : a.Has x) (hb : b.Has y) : (a.minus b).Has (x-y) := by
  simp only [Has,Box.minus,Int.cast_sub]
  exact ⟨sub_le_sub ha.1 hb.2,sub_le_sub ha.2 hb.1⟩
theorem Has.opp (ha : a.Has x) : a.opp.Has (-x) := by
  simp only [Has,Box.opp,Int.cast_neg]
  exact ⟨neg_le_neg ha.2,neg_le_neg ha.1⟩
theorem Has.orient (ha : a.Has x) (s : Bool) : (a.orient s).Has (sn s*x) := by
  cases s
  · simpa only [Box.orient,sn,neg_one_mul,Bool.false_eq_true,ite_false] using ha.opp
  · simpa only [Box.orient,sn,one_mul,ite_true] using ha
theorem Has.twice (ha : a.Has x) : a.twice.Has (2*x) := by
  simp only [Has,Box.twice,Int.cast_mul,Int.cast_ofNat]
  exact ⟨by linarith [ha.1],by linarith [ha.2]⟩
private theorem lower_prod {l r a b x y w : ℝ} (hx : l ≤ x ∧ x ≤ r)
    (hy : a ≤ y ∧ y ≤ b) (h : w ≤ min (min (l*a) (l*b)) (min (r*a) (r*b))) :
    w ≤ x*y := by
  have base (s : ℝ) (hs : w ≤ min (s*a) (s*b)) : w ≤ s*y := by
    rcases le_total 0 s with h'|h'
    · exact ((le_min_iff.mp hs).1).trans (mul_le_mul_of_nonneg_left hy.1 h')
    · exact ((le_min_iff.mp hs).2).trans (mul_le_mul_of_nonpos_left hy.2 h')
  rcases le_total 0 y with e|e
  · exact (base _ (le_min_iff.mp h).1).trans (mul_le_mul_of_nonneg_right hx.1 e)
  · exact (base _ (le_min_iff.mp h).2).trans (mul_le_mul_of_nonpos_right hx.2 e)
theorem Has.times (ha : a.Has x) (hb : b.Has y) : (a.times b).Has (x*y) := by
  simp only [Has,Box.times,Int.cast_min,Int.cast_max,Int.cast_mul]
  constructor
  · exact lower_prod ha hb le_rfl
  · rw [← neg_le_neg_iff,← neg_mul]
    refine lower_prod ⟨neg_le_neg ha.2,neg_le_neg ha.1⟩ hb ?_
    simp [neg_mul,le_min_iff,neg_le_neg_iff,le_max_iff]

end Box

structure TileBox where
  x : Box
  y : Box
  u : Box
  v : Box

namespace TileBox

def Good (a : TileBox) (p : Tile) : Prop :=
  a.x.Has (scale*p.x) ∧ a.y.Has (scale*p.y) ∧ a.u.Has (scale*p.u) ∧ a.v.Has (scale*p.v)

def cx (a : TileBox) (s t : Bool) : Box :=
  (a.x.twice.plus (a.u.orient s)).minus (a.v.orient t)
def cy (a : TileBox) (s t : Bool) : Box :=
  (a.y.twice.plus (a.v.orient s)).plus (a.u.orient t)
def nx (a : TileBox) (k d : Bool) : Box := (if k then a.v.opp else a.u).orient d
def ny (a : TileBox) (k d : Bool) : Box := (if k then a.u else a.v).orient d

variable {a b : TileBox} {p q : Tile}

theorem Good.cx (ha : a.Good p) (s t : Bool) : (a.cx s t).Has (scale*p.cx s t) := by
  convert (ha.1.twice.plus (ha.2.2.1.orient s)).minus (ha.2.2.2.orient t) using 1
  · rfl
  · unfold Tile.cx; ring
theorem Good.cy (ha : a.Good p) (s t : Bool) : (a.cy s t).Has (scale*p.cy s t) := by
  convert (ha.2.1.twice.plus (ha.2.2.2.orient s)).plus (ha.2.2.1.orient t) using 1
  · rfl
  · unfold Tile.cy; ring
theorem Good.nx (ha : a.Good p) (k d : Bool) : (a.nx k d).Has (scale*p.normalX k d) := by
  cases k
  · convert ha.2.2.1.orient d using 1
    · rfl
    · simp [Tile.normalX]; ring
  · convert ha.2.2.2.opp.orient d using 1
    · rfl
    · simp [Tile.normalX]; ring
theorem Good.ny (ha : a.Good p) (k d : Bool) : (a.ny k d).Has (scale*p.normalY k d) := by
  cases k
  · convert ha.2.2.2.orient d using 1
    · rfl
    · simp [Tile.normalY]; ring
  · convert ha.2.2.1.orient d using 1
    · rfl
    · simp [Tile.normalY]; ring

def wallCheck (a : TileBox) (r : Box) (s t : Bool) : Bool :=
  let x := a.cx s t
  let y := a.cy s t
  decide ((x.times x).r + (y.times y).r ≤ (r.twice.times r.twice).l)

def faceCheck (a b : TileBox) (k d s t : Bool) : Bool :=
  let x := (b.cx s t).minus a.x.twice
  let y := (b.cy s t).minus a.y.twice
  decide (scale*scale ≤ ((a.nx k d).times x).l + ((a.ny k d).times y).l)

theorem wall_sound {w : Box} {r : ℝ} (ha : a.Good p) (hr : w.Has (scale*r))
    (s t : Bool) (h : wallCheck a w s t = true) : Wall p r s t := by
  have h1 := ((ha.cx s t).times (ha.cx s t)).2
  have h2 := ((ha.cy s t).times (ha.cy s t)).2
  have h3 := (hr.twice.times hr.twice).1
  simp only [wallCheck,decide_eq_true_eq] at h
  have h4 := (Int.cast_le (R:=ℝ)).mpr h
  rw [Int.cast_add] at h4
  unfold Wall
  apply le_of_mul_le_mul_left _ (pow_pos scale_pos 2)
  linarith only [h1,h2,h3,h4]

theorem face_sound (ha : a.Good p) (hb : b.Good q)
    (k d s t : Bool) (h : faceCheck a b k d s t = true) : Face p q k d s t := by
  have h1 := ((ha.nx k d).times ((hb.cx s t).minus ha.1.twice)).1
  have h2 := ((ha.ny k d).times ((hb.cy s t).minus ha.2.1.twice)).1
  simp only [faceCheck,decide_eq_true_eq] at h
  have h3 := (Int.cast_le (R:=ℝ)).mpr h
  rw [Int.cast_mul,Int.cast_add] at h3
  unfold Face
  apply le_of_mul_le_mul_left _ (pow_pos scale_pos 2)
  linarith only [h1,h2,h3]

end TileBox
end ElevenRoot
