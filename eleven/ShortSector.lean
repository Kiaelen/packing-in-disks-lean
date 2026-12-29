module
public import ShortPlanes

@[expose] public section

/-! ## Dual certificate for one separating direction

For a proposed lower price on an angle, add a nonnegative multiple
of the separating-axis surplus. At a given angle the two price
expressions are affine in the two independent centers. Their maxima
can therefore be taken on the vertices of the two trapezoids.
-/
namespace ElevenPilot.Short
open Real Twelve
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 4096

structure Stamp where
  body : Quad
  price : Price

structure Cut where
  a : Axis
  rev : Bool
  c : Bool
  d : Bool
  weight : ℕ

variable {P Q : Stamp} {q o : Square} {g : Cut} {a b k : ℤ}

def Cut.x (g : Cut) (z : Vertex) :=
  g.a.u*z.x+g.a.v*z.y-sign g.c*500000
def Cut.y (g : Cut) (z : Vertex) :=
  sign g.rev*(g.a.v*z.x-g.a.u*z.y)-sign g.d*500000

def Cut.X (g : Cut) (x y : ℝ) := g.a.dot x y-(sign g.c:ℝ)*500000
def Cut.Y (g : Cut) (x y : ℝ) := (sign g.rev:ℝ)*g.a.cross x y-(sign g.d:ℝ)*500000

def Cut.flat (g : Cut) (P : Stamp) :=
  P.body.peak fun z =>
    P.price.raw z + (g.weight:ℤ)*(-g.a.u*z.x-g.a.v*z.y-500000)

def Cut.shift (g : Cut) (Q : Stamp) (k : ℤ) :=
  Q.body.peak fun z =>
    100000000*Q.price.raw z -
      (g.weight:ℤ)*Chord.height (-g.x z) (-g.y z) k

def Cut.constant (g : Cut) (P Q : Stamp) (q o : Square) (bias : ℤ) :=
  P.price.plane (localX q) (localY q)+Q.price.plane (localX o) (localY o)+
  (bias:ℝ)*1000000 + g.weight*(-g.a.local q-500000)

def Cut.vary (g : Cut) (o : Square) (t : ℝ) :=
  wave (g.weight*g.X (localX o) (localY o)) (g.weight*g.Y (localX o) (localY o)) t

def Cut.check (g : Cut) (P Q : Stamp) (bias a b k : ℤ) : Bool :=
  decide (100000000*(g.flat P + bias*1000000) + g.shift Q k +
    (g.weight:ℤ)*38000000*(b-a)^2 ≤ 1000000*unit16 k)

theorem flat_bound (g : Cut) (h : Enclosed P.body q) :
    P.price.plane (localX q) (localY q) + g.weight*(-g.a.local q-500000) ≤ g.flat P := by
  refine Quad.Fits.bound h (fun x y => P.price.plane x y +
    g.weight*(-g.a.dot x y-500000))
    (fun z => P.price.raw z+(g.weight:ℤ)*(-g.a.u*z.x-g.a.v*z.y-500000))
    (P.price.x-(g.weight:ℝ)*g.a.u) (P.price.y-(g.weight:ℝ)*g.a.v)
    ((P.price.c:ℝ)*1000000-g.weight*500000) ?_ ?_
  · intro x y
    unfold Price.plane Axis.dot
    ring
  · intro z
    unfold Axis.dot
    rw [Price.plane_at]
    push_cast
    exact le_of_eq (by ring)

theorem shift_bound (g : Cut) (h : Enclosed Q.body o)
    (hk : -5760≤k) (hu : k≤8640) :
    100000000*(Q.price.plane (localX o) (localY o) + g.vary o (degrees k)) ≤
      g.shift Q k := by
  let v := degrees k
  let w := (g.weight:ℝ)
  let u := (g.a.u:ℝ)
  let z := (g.a.v:ℝ)
  let r := (sign g.rev:ℝ)
  refine Quad.Fits.bound h (fun x y => 100000000*(Q.price.plane x y+
    wave (w*g.X x y) (w*g.Y x y) v))
    (fun t => 100000000*Q.price.raw t -
      (g.weight:ℤ)*Chord.height (-g.x t) (-g.y t) k)
    (100000000*(Q.price.x + w*(u*cos v+r*z*sin v)))
    (100000000*(Q.price.y + w*(z*cos v-r*u*sin v)))
    (100000000*((Q.price.c:ℝ)*1000000-w*500000*(sign g.c*cos v+sign g.d*sin v))) ?_ ?_
  · intro x y
    unfold Price.plane wave Cut.X Cut.Y Axis.dot Axis.cross u z r
    ring
  · intro t
    have H := Chord.height_bound (-g.x t) (-g.y t) k hk hu
    unfold Chord.H Chord.projection at H
    have hx : (g.x t:ℝ) = g.X t.x t.y := by
      unfold Cut.x Cut.X Axis.dot
      push_cast
      rfl
    have hy : (g.y t:ℝ) = g.Y t.x t.y := by
      unfold Cut.y Cut.Y Axis.cross
      push_cast
      rfl
    rw [Int.cast_neg,Int.cast_neg,hx,hy] at H
    rw [Price.plane_at]
    push_cast
    unfold wave w v
    linarith only [mul_le_mul_of_nonneg_left H (Nat.cast_nonneg (α:=ℝ) g.weight)]

theorem cut_endpoint (hp : Enclosed P.body q) (hq : Enclosed Q.body o)
    (hk : -5760≤k) (hu : k≤8640) (ha : a≤b) (hb : b-a≤2880) {bias : ℤ}
    (check : g.check P Q bias a b k=true) :
    g.constant P Q q o bias + g.vary o (degrees k) +
      ((g.weight:ℝ)*5000000)*(degrees b-degrees a)^2/4 ≤ 10^14*degrees k := by
  unfold Cut.check at check
  have c := Int.cast_le (R:=ℝ) |>.mpr (of_decide_eq_true check)
  push_cast at c
  have m := mul_le_mul_of_nonneg_left (ticks_allowance ha hb).2 (Nat.cast_nonneg (α:=ℝ) g.weight)
  unfold Cut.constant
  linarith only [flat_bound g hp,shift_bound g hq hk hu,c,m,unit16_le k]

private theorem sign_dominates (v : ℝ) (s : Bool) : (sign s:ℝ)*v ≤ |v| := by
  cases s
  · simpa [sign] using le_abs_self v
  · simpa [sign] using neg_le_abs v

theorem cut_sound (hp : Enclosed P.body q) (hq : Enclosed Q.body o)
    (hbq : wide o) (hg : g.a.Cardinal)
    {t : ℝ} (sep : g.a.blocked g.rev q o t) {bias : ℤ}
    (ha : -5760 ≤ a) (hb : b ≤ 8640) (h : a ≤ b) (hd : b-a ≤ 2880)
    (lo : degrees a ≤ t) (hi : t ≤ degrees b)
    (ca : g.check P Q bias a b a=true) (cb : g.check P Q bias a b b=true) :
    P.price.rate q + Q.price.rate o + (bias:ℝ)/10^8 ≤ t := by
  have c₁ := cut_endpoint hp hq ha (h.trans hb) h hd ca
  have c₂ := cut_endpoint hp hq (ha.trans h) hb h hd cb
  have norm : |(g.weight:ℝ)*g.X (localX o) (localY o)|+
      |(g.weight:ℝ)*g.Y (localX o) (localY o)| ≤ (g.weight:ℝ)*5000000 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),←mul_add]
    exact mul_le_mul_of_nonneg_left (Axis.control hg hbq g.rev g.c g.d) (by positivity)
  have e := interpolate norm lo hi (ticks_allowance h hd).1 c₁ c₂
  have f : 0 ≤ -g.a.local q-500000 +
      g.X (localX o) (localY o)*cos t + g.Y (localX o) (localY o)*sin t := by
    unfold Axis.blocked Axis.local at sep
    unfold Cut.X Cut.Y Axis.local
    linarith only [sep,sign_dominates (cos t) g.c,sign_dominates (sin t) g.d]
  unfold Cut.constant wave at e
  unfold Price.rate
  linarith only [e,mul_nonneg (Nat.cast_nonneg (α:=ℝ) g.weight) f]

end
end ElevenPilot.Short
