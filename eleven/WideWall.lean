module
public import WideMotion

@[expose] public section
namespace LocalEleven
open ElevenRoot SquareGrid
noncomputable section
set_option maxHeartbeats 2400000
variable {d : Motion} {p : Tile} {x y a b r : ℝ}

def wallCorrection (d : Motion) (x y a b : ℝ) : ℝ :=
  -1.9*d.dx*d.dx + -1.9*d.dy*d.dy +
  (1.9*b)*d.dx*d.s + (-1.9*a)*d.dy*d.s + ((x*a+y*b)/2-0.942)*d.s*d.s

theorem corner_square (hp : p.Unit) (s t : Bool) :
    (ox p s t)^2+(oy p s t)^2=2 := by
  unfold Tile.Unit at hp
  cases s <;> cases t <;> norm_num [ox,oy,sn] <;> linarith only [hp]

private theorem stability (_hd : Wide d) (h1 : a^2+b^2=2) :
    0.95*((2*d.dx-d.s*b)^2+(2*d.dy+d.s*a)^2)-38*(1-d.c)^2 ≤
    (2*d.dx+(d.RX a b-a))^2+(2*d.dy+(d.RY a b-b))^2 := by
  let u := 2*d.dx-d.s*b
  let v := 2*d.dy+d.s*a
  let w := 1-d.c
  have hx : 2*d.dx+(d.RX a b-a)=u-w*a := by unfold u w Motion.RX; ring
  have hy : 2*d.dy+(d.RY a b-b)=v-w*b := by unfold v w Motion.RY; ring
  rw [hx,hy]
  change 0.95*(u^2+v^2)-38*w^2 ≤ _
  have he := congrArg (fun z : ℝ => z*w^2) h1
  linarith only [he,sq_nonneg (u-20*w*a),sq_nonneg (v-20*w*b)]

theorem wide_wall (hd : Wide d) (hp : p.Unit) (hr : r ≤ 5/2) (hr' : 0 ≤ r)
    (wall : ∀ z, closed (d.act p).pose 1 z → z.1^2+z.2^2 ≤ r^2)
    (o : Offset p a b) (ha : a^2+b^2=2) (hx : x = 2*p.x+a) (hy : y = 2*p.y+b)
    (h : x^2+y^2=(2*r)^2) :
    0 ≤ linearWall d x y a b + wallCorrection d x y a b := by
  have hx' : |x| ≤ 5 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg y]
  have hy' : |y| ≤ 5 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
  obtain ⟨ab,bb⟩ := o.small hp
  have ha' := (abs_le.mp (dot_bound hx' hy' ab bb)).2
  have norm := mul_le_mul_of_nonneg_right ha' (sq_nonneg (1-d.c))
  have z := wall _ (o.move hd.valid).closed
  have z' : (x+(2*d.dx+(d.RX a b-a)))^2+
      (y+(2*d.dy+(d.RY a b-b)))^2 ≤ (2*r)^2 := by
    simp only [point,Motion.act] at z
    rw [hx,hy]
    linarith only [z]
  have lhs : 0 ≤ linearWall d x y a b + (1-d.c)*(x*a+y*b) -
      ((2*d.dx+(d.RX a b-a))^2+(2*d.dy+(d.RY a b-b))^2)/2 := by
    unfold linearWall Motion.RX Motion.RY
    unfold Motion.RX Motion.RY at z'
    linarith only [z',h]
  have e : 1-d.c = d.s^2/2+(1-d.c)^2/2 := by linarith only [hd.valid.1]
  have h2 := congrArg (fun w : ℝ => w*(x*a+y*b)) e
  have h3 := congrArg (fun w : ℝ => w*d.s^2) ha
  unfold wallCorrection
  linarith only [lhs,stability hd ha,norm,h2,h3,hd.correction,sq_nonneg d.s]

end
end LocalEleven
