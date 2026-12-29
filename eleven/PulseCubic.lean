module
public import PulseEnvelope
@[expose] public section

/-!
## A polynomial envelope for admissible center coordinates

The replacement by a cubic is uniform on [0,.564]. On the first
interval we use a chord with initial intercept P−3/2. On later
intervals we retain the cubic's actual endpoint values.
-/
namespace ElevenPilot.Badge.Pulse
open Real Twelve Pressure
noncomputable section
set_option maxHeartbeats 2600000

def lin (P ρ : ℝ) := 1/2-ρ*(P-1)
def quad (P ρ : ℝ) := -(48/100)*(P-3/2)-min 0 ρ/2
def cub (P ρ : ℝ) := 1/3-min 0 ρ*(P-1)/6+max 0 ρ/4
def poly (P ρ v : ℝ) := P-3/2-lin P ρ*v+quad P ρ*v^2+cub P ρ*v^3
def slope (P ρ t : ℝ) := lin P ρ-max 0 (quad P ρ*t+cub P ρ*t^2)
def intercept (P ρ t : ℝ) := P-3/2-slope P ρ t*t

variable {P ρ v t a b z : ℝ}

theorem cub_nonneg (hp : 3/2 ≤ P) (ρ : ℝ) : 0 ≤ cub P ρ := by
  unfold cub
  linarith only [le_max_left (0:ℝ) ρ,
    mul_nonpos_of_nonpos_of_nonneg (min_le_left 0 ρ) (show 0 ≤ P-1 by linarith only [hp])]

theorem width_bound (hp : 3/2 ≤ P) (ρ : ℝ) (hv : 0 ≤ v) (hu : v ≤ 564/1000) :
    width P ρ v ≤ poly P ρ v := by
  have hs := small_sin hv (by linarith only [hu])
  have hc := sub_nonneg.mpr (cos_le_one v)
  have hp' : 0 ≤ P-1 := by linarith only [hp]
  have ht : 48/100*v^2 ≤ 1-cos v := by
    linarith only [cosine_bound hv,sq_nonneg v,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv hu 2) (sq_nonneg v)]
  have h₀ : v-2*v^3/3 ≤ sin v*cos v := by
    have a := sin_ge_sub_cube (show 0 ≤ 2*v by linarith only [hv])
    rw [sin_two_mul] at a
    linarith only [a]
  have h₁ := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hp)
  have h₂ := sq_nonneg (1-cos v)
  unfold width H poly lin quad cub
  rw [abs_of_nonneg hs]
  rcases le_total 0 ρ with hr|hr
  · rw [min_eq_left hr,max_eq_right hr]
    have h₃ := mul_le_mul_of_nonneg_left (sin_le hv) hp'
    have h₄ := mul_le_mul (show 1-cos v ≤ v^2/2 by
      linarith only [one_sub_sq_div_two_le_cos (x:=v)]) (sin_le hv) hs (by positivity)
    linarith only [h₀,h₁,h₂,mul_le_mul_of_nonneg_left h₃ hr,
      mul_le_mul_of_nonneg_left h₄ hr,mul_nonneg hr (sq_nonneg (sin v))]
  · rw [min_eq_right hr,max_eq_left hr]
    have h₃ := mul_le_mul_of_nonneg_left (sin_ge_sub_cube hv) hp'
    linarith only [h₀,h₁,h₂,mul_le_mul_of_nonpos_left h₃ hr,
      mul_nonpos_of_nonpos_of_nonneg hr (mul_nonneg hc hs),
      mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hs (sin_le hv) 2) hr]

theorem chord (hp : 3/2 ≤ P) (ρ : ℝ) (hv : 0 ≤ v) (ht : v ≤ t) :
    poly P ρ v ≤ P-3/2-slope P ρ t*v := by
  have ha : 0 ≤ t := hv.trans ht
  have hb := cub_nonneg hp ρ
  have hh : (quad P ρ+cub P ρ*v)*v ≤ max 0 (quad P ρ*t+cub P ρ*t^2) := by
    rcases le_total (quad P ρ+cub P ρ*v) 0 with h|h
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg h hv) (le_max_left _ _)
    apply le_trans _ (le_max_right _ _)
    linarith only [mul_le_mul_of_nonneg_left ht h,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hb) ha]
  unfold poly slope
  linarith only [mul_le_mul_of_nonneg_right hh hv]

theorem vertex (hp : 3/2 ≤ P) (ρ : ℝ) (ht : 0 ≤ t) :
    poly P ρ t ≤ intercept P ρ t := chord hp ρ ht le_rfl

theorem secant (hp : 3/2 ≤ P) (ha : a ≤ v) (hb : v ≤ b)
    (hc : 0 ≤ quad P ρ+cub P ρ*(2*a+b)) :
    (b-a)*poly P ρ v ≤ (b-v)*poly P ρ a+(v-a)*poly P ρ b := by
  have hd : 0 ≤ quad P ρ+cub P ρ*(a+b+v) := by
    linarith only [hc,mul_le_mul_of_nonneg_left ha (cub_nonneg hp ρ)]
  have hu := mul_nonneg (mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr ha))
    (mul_nonneg (sub_nonneg.mpr (ha.trans hb)) hd)
  unfold poly
  linarith only [hu]

theorem decreasing (hp : 3/2 ≤ P) (ht : 0 ≤ t) (hv : t ≤ v) (hu : v ≤ z)
    (hm : 0 ≤ lin P ρ-max 0 (quad P ρ)*(z+t)-cub P ρ*(z^2+z*t+t^2)) :
    poly P ρ v ≤ poly P ρ t := by
  have hh : 0 ≤ lin P ρ-quad P ρ*(v+t)-cub P ρ*(v^2+v*t+t^2) := by
    have hh : quad P ρ*(v+t) ≤ max 0 (quad P ρ)*(z+t) :=
      mul_le_mul (le_max_right _ _) (by linarith only [hu]) (by linarith only [ht,hv])
        (le_max_left _ _)
    have h₂ : v^2+v*t+t^2 ≤ z^2+z*t+t^2 := by
      linarith only [pow_le_pow_left₀ (ht.trans hv) hu 2,mul_le_mul_of_nonneg_right hu ht]
    linarith only [hm,hh,mul_le_mul_of_nonneg_left h₂ (cub_nonneg hp ρ)]
  unfold poly
  linarith only [mul_nonneg (sub_nonneg.mpr hv) hh]

theorem affine_strict {x y d : ℝ} (ha : a ≤ v) (hb : v ≤ b)
    (hl : x+y*a < d) (hu : x+y*b < d) :
    x+y*v < d := by
  rcases le_total 0 y with h|h
  · linarith only [hu,mul_le_mul_of_nonneg_left hb h]
  · linarith only [hl,mul_le_mul_of_nonpos_left ha h]

theorem chord_gain (hp : 3/2 ≤ P) (hv : 0 ≤ v) (hu : v ≤ 564/1000)
    (ht : v ≤ t) (hl : rate*(P-3/2) < z) (hr : t+rate*intercept P ρ t < z) :
    v+rate*width P ρ v < z := by
  have hh := (width_bound hp ρ hv hu).trans (chord hp ρ hv ht)
  have hs := affine_strict (x:=rate*(P-3/2)) (y:=1-rate*slope P ρ t) (d:=z)
    hv ht (by linarith only [hl]) (by unfold intercept at hr;linarith only [hr])
  linarith only [hs,mul_le_mul_of_nonneg_left hh rate_pos.le]

end
end ElevenPilot.Badge.Pulse
