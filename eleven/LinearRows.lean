module
public import Points
public import LocalData

@[expose] public section
namespace LocalEleven
open ElevenRoot SquareGrid
noncomputable section
set_option maxHeartbeats 2200000

variable {p q : Tile} {a b x y m r : ℝ} {d e : Motion}

def linearWall (d : Motion) (x y a b : ℝ) :=
  (-2*x)*d.dx + (-2*y)*d.dy + (x*b-y*a)*d.s

theorem wall_necessary (hd : d.Small m) (hp : p.Unit) (hr : r ≤ 5/2) (hr' : 0 ≤ r)
    (wall : ∀ z, closed (d.act p).pose 1 z → z.1^2+z.2^2 ≤ r^2)
    (o : Offset p a b) (hx : x = 2*p.x+a) (hy : y = 2*p.y+b)
    (h : x^2+y^2=(2*r)^2) : -40*m^2 ≤ linearWall d x y a b := by
  have hx' : |x| ≤ 5 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg y]
  have hy' : |y| ≤ 5 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
  obtain ⟨ha,hb⟩ := o.small hp
  have h1 := mul_le_mul hd.co (dot_bound hx' hy' ha hb) (abs_nonneg _) (sq_nonneg _)
  rw [← abs_mul,abs_le] at h1
  let dx := 2*d.dx + (d.RX a b-a)
  let dy := 2*d.dy + (d.RY a b-b)
  have z := wall _ (o.move hd.valid).closed
  have z' : (x+dx)^2+(y+dy)^2 ≤ (2*r)^2 := by
    simp only [point,Motion.act] at z
    unfold dx dy
    rw [hx,hy]
    linarith only [z]
  have w : x*dx+y*dy ≤ 0 := by
    nlinarith only [z',h,sq_nonneg dx,sq_nonneg dy]
  have id : linearWall d x y a b = (d.c-1)*(x*a+y*b)-(x*dx+y*dy) := by
    unfold linearWall dx dy Motion.RX Motion.RY
    ring
  linarith only [id,h1,w,sq_nonneg m]

def Near (i : ℤ) (x : ℝ) : Prop := |(i:ℝ) - S*x| ≤ 1

private lemma round_down {i : ℤ} (h : Near i x) (hy : |y| ≤ m) :
    (S:ℝ)*(x*y)-m ≤ (i:ℝ)*y := by
  have z := mul_le_mul h hy (abs_nonneg _) zero_le_one
  rw [← abs_mul,one_mul] at z
  linarith [abs_le.mp z]

private lemma absorb (h : d.Small m) :
    -(E:ℝ)*m ≤ S*(-40*m^2) - 6*m := by
  have hm : m^2 ≤ m/10000 := by nlinarith [h.nonneg,h.limit]
  norm_num [E,S]
  linarith only [h.nonneg,hm]

theorem rounded_wall (hd : d.Small m) (h : -40*m^2 ≤ linearWall d x y a b)
    {i j k : ℤ} (hi : Near i (-2*x)) (hj : Near j (-2*y)) (hk : Near k (x*b-y*a)) :
    -(E:ℝ)*m ≤ (i:ℝ)*d.dx+j*d.dy+k*d.s := by
  have z := mul_le_mul_of_nonneg_left h (by norm_num [S] : (0:ℝ) ≤ S)
  unfold linearWall at z
  linarith only [round_down hi hd.x,round_down hj hd.y,round_down hk hd.spin,absorb hd,z,hd.nonneg]

theorem rounded_pair (hd : d.Small m) (he : e.Small m) {u v : ℝ}
    (h : -40*m^2 ≤ linearGap d e u v x y a b) {i j k l : ℤ}
    (hi : Near i (2*u)) (hj : Near j (2*v)) (hk : Near k (u*y-v*x))
    (hl : Near l (v*a-u*b) ∨ e.s=0) :
    -(E:ℝ)*m ≤ (i:ℝ)*(e.dx-d.dx)+j*(e.dy-d.dy)+k*d.s+l*e.s := by
  have z := mul_le_mul_of_nonneg_left h (by norm_num [S] : (0:ℝ) ≤ S)
  have hx : |e.dx-d.dx| ≤ 2*m := (abs_sub _ _).trans (by linarith [he.x,hd.x])
  have hy : |e.dy-d.dy| ≤ 2*m := (abs_sub _ _).trans (by linarith [he.y,hd.y])
  have hs : (S:ℝ)*((v*a-u*b)*e.s)-m ≤ l*e.s := by
    rcases hl with h|h
    · exact round_down h he.spin
    · simpa only [h,mul_zero,zero_sub,neg_nonpos] using hd.nonneg
  unfold linearGap at z
  linarith only [round_down hi hx,round_down hj hy,round_down hk hd.spin,hs,z,absorb hd]

end
end LocalEleven
