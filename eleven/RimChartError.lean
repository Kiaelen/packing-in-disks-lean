module
public import RimChartSample
@[expose] public section

/-!
## Position error from a common orientation and three local bounds

Each coordinate error after a rotation is at most the norm
of the original error. This avoids paying for both components twice.
-/
namespace ElevenPilot.Clearing.Chart
open Real Twelve
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

variable {u v X Y r x y : ℝ} {p : Sample} {q : Square}

theorem product (a : |u| ≤ x) (b : |v| ≤ y) : |u*v| ≤ x*y := by
  rw [abs_mul]
  exact mul_le_mul a b (abs_nonneg _) ((abs_nonneg _).trans a)

private theorem small (a : ℝ) (hx : |x| ≤ 5/1000) (hy : |y| ≤ 5/1000) :
    |cos a*x-sin a*y| ≤ 71/10000 ∧ |sin a*x+cos a*y| ≤ 71/10000 := by
  have e : (cos a*x-sin a*y)^2+(sin a*x+cos a*y)^2=x^2+y^2 := by
    linear_combination (x^2+y^2) * sin_sq_add_cos_sq a
  have f := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have g := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at f g
  constructor <;> apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp <;>
    rw [sq_abs] <;> linarith only [f,g,e,sq_nonneg (cos a*x-sin a*y),sq_nonneg (sin a*x+cos a*y)]

private theorem shift (hx : |u-X| ≤ 72/10000) (hy : |v-Y| ≤ 72/10000)
    (x' : |X| ≤ 166/100) (y' : |Y| ≤ 166/100)
    (hr : |r| ≤ 14/1000) :
    |u*cos r-v*sin r-X| ≤ 31/1000 := by
  have hu : |u| ≤ 1668/1000 :=
    abs_le.mpr (by constructor <;> linarith only [abs_le.mp hx,abs_le.mp x'])
  have hv : |v| ≤ 1668/1000 :=
    abs_le.mpr (by constructor <;> linarith only [abs_le.mp hy,abs_le.mp y'])
  have hc : |cos r-1| ≤ 1/10000 := by
    have e := pow_le_pow_left₀ (abs_nonneg _) hr 2
    rw [sq_abs] at e
    rw [abs_of_nonpos (sub_nonpos.mpr (cos_le_one _))]
    linarith only [e,one_sub_sq_div_two_le_cos (x:=r)]
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp hx,abs_le.mp (product hu hc),
    abs_le.mp (product hv (abs_sin_le_abs.trans hr))]

def first (p : Sample) (q : Square) :=
  cos (val p.a+π)*q.a-sin (val p.a+π)*q.b
def second (p : Sample) (q : Square) :=
  sin (val p.a+π)*q.a+cos (val p.a+π)*q.b

theorem world (h : Sound p)
    (hx : |q.a-val p.x| ≤ 5/1000) (hy : |q.b-val p.y| ≤ 5/1000)
    (hr : |r| ≤ 14/1000) :
    |first p q*cos r-second p q*sin r-val p.X| ≤ 31/1000 ∧
    |second p q*cos r+first p q*sin r-val p.Y| ≤ 31/1000 := by
  obtain ⟨u,v⟩ := small (val p.a+π) hx hy
  have x : |first p q-val p.X| ≤ 72/10000 := by
    unfold first
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp u,abs_le.mp h.px,
      abs_le.mp (product h.ca h.x),abs_le.mp (product h.sa h.y)]
  have y : |second p q-val p.Y| ≤ 72/10000 := by
    unfold second
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp v,abs_le.mp h.py,
      abs_le.mp (product h.sa h.x),abs_le.mp (product h.ca h.y)]
  refine ⟨shift x y h.X h.Y hr,?_⟩
  have x' : |-first p q- -val p.X| ≤ 72/10000 := by
    rw [show -first p q- -val p.X=-(first p q-val p.X) by ring,abs_neg]; exact x
  have y' := shift y x' h.Y (by rw [abs_neg]; exact h.X) hr
  simpa only [neg_mul,sub_neg_eq_add] using y'

end
end ElevenPilot.Clearing.Chart
