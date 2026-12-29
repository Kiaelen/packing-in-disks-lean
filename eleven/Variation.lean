module
public import Motion

@[expose] public section
/-! ## Uniform first-order errors for contact rows -/
namespace LocalEleven
open ElevenRoot
noncomputable section
set_option maxHeartbeats 2200000

variable {d e : Motion} {m : ℝ}

def ex (d e : Motion) (a b : ℝ) := 2*(e.dx-d.dx) + (e.RX a b-a)
def ey (d e : Motion) (a b : ℝ) := 2*(e.dy-d.dy) + (e.RY a b-b)

def linearGap (d e : Motion) (u v x y a b : ℝ) :=
  (2*u)*(e.dx-d.dx)+(2*v)*(e.dy-d.dy)+(u*y-v*x)*d.s+(v*a-u*b)*e.s

def projected (d e : Motion) (u v x y a b : ℝ) :=
  d.RX u v * (x+ex d e a b)+d.RY u v * (y+ey d e a b)

lemma move_bound (hd : d.Small m) (he : e.Small m)
    {a b : ℝ} (ha : |a| ≤ 2) (hb : |b| ≤ 2) :
    |ex d e a b| ≤ 8*m ∧ |ey d e a b| ≤ 8*m := by
  have aux : m^2 ≤ m := by nlinarith [hd.nonneg,hd.limit]
  constructor
  · unfold ex
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have tr := (abs_sub _ _).trans (add_le_add he.x hd.x)
    linarith only [tr,he.rx ha hb,aux]
  · unfold ey
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have tr := (abs_sub _ _).trans (add_le_add he.y hd.y)
    linarith only [tr,he.ry ha hb,aux]

lemma dot_bound {u v x y r b : ℝ} (hu : |u| ≤ r) (hv : |v| ≤ r)
    (hx : |x| ≤ b) (hy : |y| ≤ b) : |u*x+v*y| ≤ 2*r*b := by
  have hr := (abs_nonneg _).trans hu
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,two_mul,add_mul]
  exact add_le_add (mul_le_mul hu hx (abs_nonneg _) hr) (mul_le_mul hv hy (abs_nonneg _) hr)

theorem projection_error (hd : d.Small m) (he : e.Small m)
    {u v x y a b : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (hx : |x| ≤ 2) (hy : |y| ≤ 2) (ha : |a| ≤ 2) (hb : |b| ≤ 2) :
    |projected d e u v x y a b - (u*x+v*y) - linearGap d e u v x y a b| ≤ 40*m^2 := by
  have eq : projected d e u v x y a b - (u*x+v*y) - linearGap d e u v x y a b =
      (d.c-1)*(u*x+v*y)+(e.c-1)*(u*a+v*b)+
      ((d.RX u v-u)*ex d e a b+(d.RY u v-v)*ey d e a b) := by
    unfold projected linearGap ex ey Motion.RX Motion.RY; ring
  have aux : (m^2+m)*1 ≤ 2*m := by nlinarith [hd.nonneg,hd.limit]
  have h1 := mul_le_mul hd.co (dot_bound hu hv hx hy) (abs_nonneg _) (sq_nonneg _)
  have h2 := mul_le_mul he.co (dot_bound hu hv ha hb) (abs_nonneg _) (sq_nonneg _)
  have h3 := dot_bound ((hd.rx hu hv).trans aux) ((hd.ry hu hv).trans aux)
    (move_bound hd he ha hb).1 (move_bound hd he ha hb).2
  rw [eq]
  rw [← abs_mul] at h1 h2
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3).trans ?_)
  apply le_of_eq; ring

theorem projection_close (hd : d.Small m) (he : e.Small m)
    {u v x y a b : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (hx : |x| ≤ 2) (hy : |y| ≤ 2) (ha : |a| ≤ 2) (hb : |b| ≤ 2) :
    |projected d e u v x y a b - (u*x+v*y)| < 1/100 := by
  have eq : projected d e u v x y a b - (u*x+v*y) =
      (d.RX u v-u)*x+(d.RY u v-v)*y+
      (d.RX u v*ex d e a b+d.RY u v*ey d e a b) := by unfold projected; ring
  have aux : (m^2+m)*1 ≤ 2*m := by nlinarith [hd.nonneg,hd.limit]
  have u' : |d.RX u v| ≤ 2 := by
    have z := (abs_le.mp ((hd.rx hu hv).trans aux))
    rw [abs_le]; constructor <;> linarith [abs_le.mp hu,hd.limit]
  have v' : |d.RY u v| ≤ 2 := by
    have z := (abs_le.mp ((hd.ry hu hv).trans aux))
    rw [abs_le]; constructor <;> linarith [abs_le.mp hv,hd.limit]
  have h1 := dot_bound ((hd.rx hu hv).trans aux) ((hd.ry hu hv).trans aux) hx hy
  have h2 := dot_bound u' v' (move_bound hd he ha hb).1 (move_bound hd he ha hb).2
  rw [eq]
  exact lt_of_le_of_lt ((abs_add_le _ _).trans (add_le_add h1 h2)) (by linarith [hd.limit])

theorem transverse_close (hd : d.Small m) (he : e.Small m)
    {u v x y a b : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (hx : |x| ≤ 2) (hy : |y| ≤ 2) (ha : |a| ≤ 2) (hb : |b| ≤ 2) :
    |d.RX u v*(y+ey d e a b) - d.RY u v*(x+ex d e a b) - (u*y-v*x)| < 1/100 := by
  have h := projection_close hd he (show |-v| ≤ 1 by rwa [abs_neg]) hu hx hy ha hb
  rw [projected,show d.RX (-v) u = -d.RY u v by unfold Motion.RY Motion.RX; ring,
    show d.RY (-v) u = d.RX u v by unfold Motion.RY Motion.RX; ring] at h
  convert h using 2
  ring

end
end LocalEleven
