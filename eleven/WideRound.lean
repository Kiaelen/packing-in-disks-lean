module
public import WideTilt
public import Slice
public import WideData
public import WideBox

@[expose] public section
namespace LocalEleven
open ElevenRoot SquareGrid
noncomputable section
set_option maxHeartbeats 3400000

structure Bounded (d : Motion) (m : ℝ) : Prop where
  wide : Wide d
  x : |d.dx| ≤ m
  y : |d.dy| ≤ m
  spin : |d.s| ≤ m

variable {d e : Motion} {a b u v x y m p q : ℝ} {i j k l r s z : ℤ}

theorem Near.down (hi : Near i x) (hy : |y| ≤ m) :
    (S:ℝ)*(x*y)-m ≤ (i:ℝ)*y := by
  have h := mul_le_mul hi hy (abs_nonneg _) zero_le_one
  rw [← abs_mul,one_mul,abs_le] at h
  linarith only [h]

theorem Near.negative (hi : Near i x) : Near (-i) (-x) := by
  simp only [Near,Int.cast_neg,mul_neg,neg_sub_neg,abs_sub_comm (S*x) (i:ℝ)]
  exact hi

theorem Bounded.nonneg (hd : Bounded d m) : 0 ≤ m := (abs_nonneg _).trans hd.spin
theorem Bounded.times (hd : Bounded d m) (hx : |x| ≤ m) : |x*d.s| ≤ m := by
  rw [abs_mul]
  exact (mul_le_mul hx hd.wide.spin (abs_nonneg _) hd.nonneg).trans
    (by linarith only [hd.nonneg])

theorem rounded_wide_wall (hd : Bounded d m)
    (h0 : 0 ≤ linearWall d x y a b + wallCorrection d x y a b)
    (hi : Near i (-2*x)) (hj : Near j (-2*y)) (hk : Near k (x*b-y*a))
    (hr : Near r (1.9*b)) (hs : Near s (-1.9*a)) (hz : Near z ((x*a+y*b)/2-0.942)) :
    -(wideFee:ℝ)*m ≤ (i:ℝ)*d.dx+j*d.dy+k*d.s - 19000000000*d.dx*d.dx -
      19000000000*d.dy*d.dy+r*d.dx*d.s+s*d.dy*d.s+z*d.s*d.s := by
  have h := mul_le_mul_of_nonneg_left h0 (by norm_num [S] : (0:ℝ) ≤ S)
  unfold linearWall wallCorrection at h
  have a0 := hi.down hd.x
  have b0 := hj.down hd.y
  have c0 := hk.down hd.spin
  have d0 := hr.down (hd.times hd.x)
  have e0 := hs.down (hd.times hd.y)
  have f0 := hz.down (hd.times hd.spin)
  norm_num only [wideFee,S,Int.cast_ofNat] at a0 b0 c0 d0 e0 f0 h ⊢
  linarith only [h,a0,b0,c0,d0,e0,f0,hd.nonneg]

def roundedBase (d e : Motion) (i j k l : ℤ) : ℝ :=
  (i:ℝ)*(e.dx-d.dx)+j*(e.dy-d.dy)+k*d.s+l*e.s

def pairLinear (d e : Motion) (u v p q : ℝ) : ℝ :=
  2*u*(e.dx-d.dx)+2*v*(e.dy-d.dy)+p*d.s+q*e.s

theorem base_round (hd : Bounded d m) (he : Bounded e m)
    (hi : Near i (2*u)) (hj : Near j (2*v)) (hk : Near k p)
    (hl : Near l q ∨ e.s=0) :
    (S:ℝ)*pairLinear d e u v p q-6*m ≤ roundedBase d e i j k l := by
  have hx : |e.dx-d.dx| ≤ 2*m := (abs_sub _ _).trans (by linarith [he.x,hd.x])
  have hy : |e.dy-d.dy| ≤ 2*m := (abs_sub _ _).trans (by linarith [he.y,hd.y])
  have hs : (S:ℝ)*(q*e.s)-m ≤ l*e.s := by
    rcases hl with h|h
    · exact h.down he.spin
    · simpa only [h,mul_zero,zero_sub,neg_nonpos] using hd.nonneg
  unfold pairLinear roundedBase
  linarith only [hi.down hx,hj.down hy,hk.down hd.spin,hs]

def flatCorrection (d e : Motion) (u v : ℝ) : ℝ :=
  2*v*d.dx*d.s + (-2*u)*d.dy*d.s + (-2*v)*e.dx*e.s + (2*u)*e.dy*e.s -
    0.484*d.s*d.s-0.484*e.s*e.s

theorem rounded_wide_flat (hd : Bounded d m) (he : Bounded e m)
    (h0 : 0 ≤ pairLinear d e u v p q + flatCorrection d e u v)
    (hi : Near i (2*u)) (hj : Near j (2*v)) (hk : Near k p)
    (hl : Near l q ∨ e.s=0) :
    -(wideFee:ℝ)*m ≤ roundedBase d e i j k l +
      j*d.dx*d.s-i*d.dy*d.s-j*e.dx*e.s+i*e.dy*e.s -
      4840000000*d.s*d.s-4840000000*e.s*e.s := by
  have h := mul_le_mul_of_nonneg_left h0 (by norm_num [S] : (0:ℝ) ≤ S)
  unfold flatCorrection at h
  have h1 := base_round hd he hi hj hk hl
  have a0 := hj.down (hd.times hd.x)
  have b0 := hi.negative.down (hd.times hd.y)
  have c0 := hj.negative.down (he.times he.x)
  have d0 := hi.down (he.times he.y)
  norm_num only [wideFee,S,Int.cast_ofNat,Int.cast_neg] at a0 b0 c0 d0 h h1 ⊢
  linarith only [h,h1,a0,b0,c0,d0,hd.nonneg]

theorem rounded_wide_tilt (hd : Bounded d m) (he : Bounded e m)
    (h0 : 0 ≤ linearGap d e u v x y a b + tiltCorrection d e u v a b)
    (hi : Near i (2*u)) (hj : Near j (2*v)) (hk : Near k (u*y-v*x)) (hl : Near l (v*a-u*b))
    (hr : Near r ((-(u*a+v*b))/2+0.017)) (hs : Near s (u*a+v*b)) :
    -(wideFee:ℝ)*m ≤ roundedBase d e i j k l +
      j*d.dx*d.s-i*d.dy*d.s-j*e.dx*d.s+i*e.dy*d.s -
      3900000000*d.s*d.s+r*e.s*e.s+s*d.s*e.s := by
  have h := mul_le_mul_of_nonneg_left h0 (by norm_num [S] : (0:ℝ) ≤ S)
  unfold tiltCorrection linearGap at h
  have h1 := base_round hd he hi hj hk (Or.inl hl)
  unfold pairLinear at h1
  have a0 := hj.down (hd.times hd.x)
  have b0 := hi.negative.down (hd.times hd.y)
  have c0 := hj.negative.down (hd.times he.x)
  have d0 := hi.down (hd.times he.y)
  have e0 := hr.down (he.times he.spin)
  have f0 := hs.down (he.times hd.spin)
  norm_num only [wideFee,S,Int.cast_ofNat,Int.cast_neg] at a0 b0 c0 d0 e0 f0 h h1 ⊢
  linarith only [h,h1,a0,b0,c0,d0,e0,f0,hd.nonneg]

end
end LocalEleven
