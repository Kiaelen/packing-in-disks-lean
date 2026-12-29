module
public import ShortSlice

@[expose] public section

/-! ## Opposite angular potentials localize a square

The two prices are evaluated at the same center. Their difference
is a nonnegative slack. On each of the selected trapezoids a small
slack controls the center in its own axes, its angular drift and the
first-order approximation to its position in the common frame.
-/
namespace ElevenPilot.Short
open Twelve Real
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

def Level (x y : ℝ) (near : Bool) (X Y L H : ℝ) : Prop :=
  if near then
    0 ≤ L-H ∧
    |(L+H)/2| ≤ 3/1000+14*(L-H) ∧
    |X-x| ≤ 14/1000+34*(L-H) ∧
    |Y-y| ≤ 14/1000+34*(L-H) ∧
    |X-x-y*((L+H)/2)| ≤ 9/1000+15/2*(L-H) ∧
    |Y-y+x*((L+H)/2)| ≤ 9/1000+15/2*(L-H)
  else 7/4000 < L-H

private theorem blend {u v x y l r : ℝ} (hl : 0≤l) (hr : 0≤r) (a : |x|≤u) (b : |y|≤v) :
    |l*x+r*y|≤l*u+r*v := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hl,abs_of_nonneg hr]
  exact add_le_add (mul_le_mul_of_nonneg_left a hl) (mul_le_mul_of_nonneg_left b hr)

theorem Level.combine {x y X Y L H W Z F G l r : ℝ} {near : Bool}
    (hl : 0≤l) (hr : 0≤r) (hs : l+r=1)
    (a : Level x y near X Y L H) (b : Level x y near W Z F G) :
    Level x y near (l*X+r*W) (l*Y+r*Z) (l*L+r*F) (l*H+r*G) := by
  cases near
  · simp only [Level,Bool.false_eq_true,ite_false] at *
    rcases hl.eq_or_lt with h|h
    · have hr' : r=1 := by linarith only [h,hs]
      rw [←h,hr']
      simpa using b
    linarith only [hs,mul_lt_mul_of_pos_left a h,mul_le_mul_of_nonneg_left b.le hr]
  simp only [Level,ite_true] at *
  obtain ⟨n,u,v,w,z,t⟩ := a
  obtain ⟨m,U,V,W',Z',T⟩ := b
  refine ⟨by linarith only [mul_nonneg hl n,mul_nonneg hr m],?_,?_,?_,?_,?_⟩
  · rw [show (l*L+r*F+(l*H+r*G))/2=l*((L+H)/2)+r*((F+G)/2) by ring]
    linarith only [blend hl hr u U,hs]
  · rw [show l*X+r*W-x=l*(X-x)+r*(W-x) by linear_combination x*hs]
    linarith only [blend hl hr v V,hs]
  · rw [show l*Y+r*Z-y=l*(Y-y)+r*(Z-y) by linear_combination y*hs]
    linarith only [blend hl hr w W',hs]
  · rw [show l*X+r*W-x-y*((l*L+r*F+(l*H+r*G))/2) =
      l*(X-x-y*((L+H)/2))+r*(W-x-y*((F+G)/2)) by linear_combination x*hs]
    linarith only [blend hl hr z Z',hs]
  · rw [show l*Y+r*Z-y+x*((l*L+r*F+(l*H+r*G))/2) =
      l*(Y-y+x*((L+H)/2))+r*(Z-y+x*((F+G)/2)) by linear_combination y*hs]
    linarith only [blend hl hr t T,hs]

structure Rail where
  low : Price
  high : Price
  near : Bool

def Rail.test (R : Rail) (t w : Vertex) : Bool :=
  let g := R.low.raw w - R.high.raw w
  let h := R.low.raw w + R.high.raw w
  let x := 100000000*(w.x-t.x)
  let y := 100000000*(w.y-t.y)
  if R.near then decide (0≤g ∧
    |h|≤600000000000+28*g ∧
    |x|≤1400000000000+34*g ∧ |y|≤1400000000000+34*g ∧
    |2000000*x-t.y*h|≤1800000000000000000+15000000*g ∧
    |2000000*y+t.x*h|≤1800000000000000000+15000000*g)
  else decide (175000000000<g)

def Rail.verify (R : Rail) (t : Vertex) (P : Quad) :=
  R.test t P.a && R.test t P.b && R.test t P.c && R.test t P.d

def Vertex.X (z : Vertex) : ℝ := (z.x:ℝ)/1000000
def Vertex.Y (z : Vertex) : ℝ := (z.y:ℝ)/1000000

def Rail.valid (R : Rail) (t : Vertex) (X Y : ℝ) :=
  Level t.X t.Y R.near (X/1000000) (Y/1000000)
    (R.low.plane X Y / 10^14) (R.high.plane X Y / 10^14)

theorem Rail.point {R : Rail} {t w : Vertex} (ok : R.test t w=true) :
    R.valid t w.x w.y := by
  unfold valid Level Vertex.X Vertex.Y
  rw [Price.plane_at,Price.plane_at]
  simp only [test] at ok
  split at ok
  · rename_i h
    simp only [h,ite_true]
    rw [decide_eq_true_eq] at ok
    obtain ⟨g,a,b,c,d,e⟩ := ok
    have g' := Int.cast_le (R:=ℝ) |>.mpr g
    have a' := Int.cast_le (R:=ℝ) |>.mpr a
    have b' := Int.cast_le (R:=ℝ) |>.mpr b
    have c' := Int.cast_le (R:=ℝ) |>.mpr c
    have d' := Int.cast_le (R:=ℝ) |>.mpr d
    have e' := Int.cast_le (R:=ℝ) |>.mpr e
    push_cast at g' a' b' c' d' e'
    refine ⟨by linarith only [g'],?_,?_,?_,?_,?_⟩
    · rw [abs_le] at a' ⊢; constructor <;> linarith only [a']
    · rw [abs_le] at b' ⊢; constructor <;> linarith only [b']
    · rw [abs_le] at c' ⊢; constructor <;> linarith only [c']
    · rw [abs_le] at d' ⊢; constructor <;> linarith only [d']
    · rw [abs_le] at e' ⊢; constructor <;> linarith only [e']
  · rename_i h
    simp only [Bool.eq_false_iff.mpr h,Bool.false_eq_true,ite_false]
    rw [decide_eq_true_eq] at ok
    have g := Int.cast_lt (R:=ℝ) |>.mpr ok
    push_cast at g
    linarith only [g]

theorem Price.plane_mix {l r : ℝ} (h : l+r=1) (P : Price) (x y u v : ℝ) :
    P.plane (l*x+r*u) (l*y+r*v)/10^14 = l*(P.plane x y/10^14)+r*(P.plane u v/10^14) := by
  unfold plane
  linear_combination (-(P.c:ℝ)/100000000)*h

theorem Rail.valid_of {R : Rail} {t : Vertex} {W : Strip} {q : Square}
    (h : W.Has (localX q) (localY q)) (check : R.verify t W.box=true) :
    Level t.X t.Y R.near q.a q.b (R.low.rate q) (R.high.rate q) := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at check
  have e : R.valid t (localX q) (localY q) := by
    refine Strip.convex h (P:=R.valid t) ?_ (point (w:=W.box.a) check.1.1.1) (point (w:=W.box.b) check.1.1.2)
      (point (w:=W.box.c) check.1.2) (point (w:=W.box.d) check.2)
    intro x y u v l r hl hr hs a b
    unfold valid at a b ⊢
    rw [Price.plane_mix hs,Price.plane_mix hs,
      show (l*x+r*u)/1000000=l*(x/1000000)+r*(u/1000000) by ring,
      show (l*y+r*v)/1000000=l*(y/1000000)+r*(v/1000000) by ring]
    exact Level.combine hl hr hs a b
  unfold valid at e
  rw [show localX q/1000000=q.a by unfold localX; ring,
      show localY q/1000000=q.b by unfold localY; ring] at e
  exact e

end
end ElevenPilot.Short
