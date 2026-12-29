module
public import FreeHeight

@[expose] public section
namespace LocalEleven
open ElevenRoot SquareGrid Quadratic
noncomputable section
set_option maxHeartbeats 2500000

structure Wide (d : Motion) : Prop where
  valid : d.Valid
  x : |d.dx| ≤ 1/32
  y : |d.dy| ≤ 1/32
  spin : |d.s| ≤ 1/32

variable {ds : Moves} {d e : Motion} {u v x y a b m : ℝ}
theorem Within.wide (g : Within ds) (i : Fin 11) : Wide (ds i) :=
  ⟨g.valid i,g.x i,g.y i,g.spin i⟩

theorem Wide.co (h : Wide d) : 0.999 ≤ d.c ∧ d.c ≤ 1 := by
  constructor <;> nlinarith only [h.valid.1,h.valid.2,abs_le.mp h.spin,sq_nonneg d.s]

theorem Wide.remainder (h : Wide d) :
    0 ≤ 1-d.c ∧ 1-d.c ≤ 0.501*d.s^2 ∧ d.s^2/2 ≤ 1-d.c := by
  obtain ⟨l,r⟩ := h.co
  exact ⟨by linarith,by nlinarith only [l,r,h.valid.1],by nlinarith only [h.valid.1,sq_nonneg (1-d.c)]⟩

theorem Wide.correction (h : Wide d) : (1-d.c)^2 ≤ 0.00025*d.s^2 := by
  have hs : d.s^2 ≤ 1/1024 := by nlinarith only [abs_le.mp h.spin]
  have a := mul_le_mul h.remainder.2.1 h.remainder.2.1 h.remainder.1
    (by positivity)
  linarith only [a,sq_nonneg d.s,mul_le_mul_of_nonneg_left hs (sq_nonneg d.s)]

theorem proj1 {r : ℝ} (hu : |u|+|v| ≤ r)
    (hx : |x| ≤ m) (hy : |y| ≤ m) : |u*x+v*y| ≤ r*m := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right hu ((abs_nonneg _).trans hx))
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hy (abs_nonneg _))

lemma one_norm (hu : u^2+v^2=1) : |u|+|v| ≤ 3/2 := by
  nlinarith only [hu,sq_abs u,sq_abs v,sq_nonneg (|u|-|v|)]

lemma unit_dot_bound (hu : u^2+v^2=1) (ha : a^2+b^2=2) : |u*a+v*b| ≤ 3/2 := by
  have h : (u*a+v*b)^2+(u*b-v*a)^2 = 2 := by
    linear_combination (a^2+b^2)*hu + ha
  nlinarith only [h,sq_abs (u*a+v*b),sq_nonneg (u*b-v*a)]

lemma Wide.diff (hd : Wide d) (he : Wide e) :
    |2*(e.dx-d.dx)| ≤ 1/8 ∧ |2*(e.dy-d.dy)| ≤ 1/8 := by
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [abs_le.mp hd.x,abs_le.mp he.x,abs_le.mp hd.y,abs_le.mp he.y]

theorem Wide.trans (hd : Wide d) (he : Wide e) (hu : u^2+v^2=1)
    (ha : a^2+b^2=2) : |u*ex d e a b+v*ey d e a b| ≤ 0.236 := by
  have h0 := proj1 (one_norm hu) (hd.diff he).1 (hd.diff he).2
  have h1 := unit_dot_bound hu ha
  have h2 := unit_dot_bound (show v^2+(-u)^2=1 by linarith only [hu]) ha
  have h3 := mul_le_mul (show |e.c-1| ≤ 0.001 by rw [abs_le]; constructor <;> linarith [he.co])
    h1 (abs_nonneg _) (by norm_num)
  have h4 := mul_le_mul he.spin h2 (abs_nonneg _) (by norm_num)
  rw [← abs_mul,abs_le] at h3 h4
  unfold ex ey Motion.RX Motion.RY
  rw [abs_le]
  constructor <;> linarith only [h3,h4,abs_le.mp h0]

theorem Wide.rx_unit (hd : Wide d) (hu : u^2+v^2=1) :
    d.RX u v ^2+d.RY u v ^2 = 1 := by
  unfold Motion.RX Motion.RY
  linear_combination (u^2+v^2)*hd.valid.1+hu

theorem Wide.corners (hd : Wide d) (he : Wide e) (hu : u^2+v^2=1)
    (ha : a^2+b^2=2) (hn : u*x+v*y=1) (hl : |u*y-v*x| ≤ 0.71) :
    0 < projected d e u v x y a b ∧
    |d.RX u v * (y+ey d e a b) - d.RY u v * (x+ex d e a b)| < 1 := by
  have hr := hd.rx_unit hu
  have h1 := abs_le.mp (hd.trans he hr ha)
  have h2 := abs_le.mp (hd.trans he
    (show (-d.RY u v)^2+(d.RX u v)^2=1 by linarith only [hr]) ha)
  have h3 := mul_le_mul hd.spin hl (abs_nonneg _) (by norm_num)
  have h4 := mul_le_mul (show |d.c| ≤ 1 by rw [abs_le]; constructor <;> linarith [hd.co])
    hl (abs_nonneg _) (by norm_num)
  rw [← abs_mul,abs_le] at h3 h4
  have h5 : d.RX u v*x+d.RY u v*y = d.c+d.s*(u*y-v*x) := by
    unfold Motion.RX Motion.RY
    linear_combination d.c*hn
  have h6 : d.RX u v*y-d.RY u v*x = d.c*(u*y-v*x)-d.s := by
    unfold Motion.RX Motion.RY
    linear_combination -d.s*hn
  constructor
  · unfold projected
    linarith only [hd.co,h1,h3,h5]
  · rw [abs_lt]
    constructor <;> linarith only [abs_le.mp hd.spin,h2,h4,h6]

end
end LocalEleven
