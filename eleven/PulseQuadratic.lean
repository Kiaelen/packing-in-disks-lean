module
public import PulseCharge
@[expose] public section

/-!
## Conservative charge bounds away from the radial strip

The sign-indefinite quadratic is bounded by its three Bernstein
coefficients, avoiding division by any variable quantity.
-/
namespace ElevenPilot.Badge.Pulse
open Real Twelve Pressure
noncomputable section
set_option maxHeartbeats 2200000

def firstCoef (V : ℝ) := 1-171/100*V
def secondCoef (U V W : ℝ) := 171/100*(V*W/6-47/100*U)

structure Funded (U V W G : ℝ) : Prop where
  pos : 0 ≤ W
  endpt : 786/1000 ≤ W ∨ 158/1000+U ≤ 89/100*V*W
  p₀ : 1712/1000*U < G
  p₁ : 2*(1712/1000*U)+firstCoef V*W < 2*G
  p₂ : 1712/1000*U+firstCoef V*W+secondCoef U V W*W^2 < G

variable {X Y p r v A B e f U V W G w : ℝ}

theorem quadratic {a b c t : ℝ} (hw : 0 ≤ w) (hu : w ≤ t)
    (h₀ : a < G) (h₁ : 2*a+b*t < 2*G) (h₂ : a+b*t+c*t^2 < G) :
    a+b*w+c*w^2 < G := by
  rcases eq_or_lt_of_le hw with he|hp
  · rw [←he];linarith only [h₀]
  apply lt_of_mul_lt_mul_left _ (sq_nonneg t)
  have hs := sub_nonneg.mpr hu
  linarith only [mul_le_mul_of_nonneg_right h₀.le (sq_nonneg (t-w)),
    mul_le_mul_of_nonneg_right h₁.le (mul_nonneg hw hs),
    mul_lt_mul_of_pos_right h₂ (pow_pos hp 2)]

theorem Funded.cost (d : Funded U V W G) (hw : 0 ≤ w) (hu : w ≤ W) :
    1712/1000*U+firstCoef V*w+secondCoef U V W*w^2 < G :=
  quadratic hw hu d.p₀ d.p₁ d.p₂

theorem Scene.paid (s : Scene X Y p r v A B e f) (d : Funded U V W G)
    (hx : X-1/2 ≤ U) (hy : V ≤ Y+1/2) (hl : 3/10 ≤ V) :
    gain e B v < v+G := by
  have hp : 0 ≤ U := by linarith only [s.x,hx]
  have hq : 0 < V := by linarith only [hl]
  have hx' : rate*(X-1/2) ≤ 1712/1000*U := (mul_le_mul_of_nonneg_left hx rate_pos.le).trans
    (mul_le_mul_of_nonneg_right rate_bounds.2 hp)
  rcases s.dichotomy with hh|⟨he,he',hm⟩
  · linarith only [hh,hx',d.p₀]
  have hs := quarter_sin he he'
  have h₀ : 0 ≤ sin (-e) := by linarith only [hs,he]
  have hu : -e ≤ 786/1000 := by linarith only [he',pi_lt_d20]
  have hv : -e ≤ W := by
    rcases d.endpt with hd|hd
    · exact hu.trans hd
    apply le_of_mul_le_mul_left _ (show 0 < 89/100*V by positivity)
    unfold fee at hm
    linarith only [hm,s.toAxial.bmax,hd,hx,mul_le_mul_of_nonneg_right hy h₀,
      mul_le_mul_of_nonneg_left hs hq.le,
      mul_le_mul_of_nonneg_left (cos_le_one (-e)) (sub_nonneg.mpr s.x.le)]
  have ha := s.coarse (x:=U+1/2) (y:=V-1/2)
    (by linarith only [hx]) (by linarith only [hy]) (by linarith only [hl]) he he'
  have hb := d.cost he hv
  have h₁ : 0 ≤ -e-(-e)^3/6 := by
    linarith only [he,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he hu 2) he]
  have h₂ := mul_le_mul_of_nonneg_right rate_bounds.1 (mul_nonneg hq.le h₁)
  have h₃ := mul_le_mul_of_nonneg_right rate_bounds.1 (mul_nonneg hp (sq_nonneg e))
  have h₄ := mul_le_mul_of_nonneg_right hv (mul_nonneg hq.le (sq_nonneg e))
  have h₅ := mul_le_mul_of_nonneg_right rate_bounds.2 hp
  unfold firstCoef secondCoef at hb
  unfold gain
  linarith only [ha,hb,h₂,h₃,h₄,h₅,mul_le_mul_of_nonneg_left hm rate_pos.le]

end
end ElevenPilot.Badge.Pulse
