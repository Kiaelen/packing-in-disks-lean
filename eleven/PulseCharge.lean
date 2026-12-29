module
public import PulseView
@[expose] public section

/-! ## The scalar charge imposed by an angular deviation -/
namespace ElevenPilot.Badge.Pulse
open Real Twelve Pressure
noncomputable section
set_option maxHeartbeats 2000000

def fee (X Y w : ℝ) := (Y+1/2)*sin w-(X-1/2)*cos w
def gain (e B v : ℝ) := v-e-rate*(B-1/2)

structure Scene (X Y p r v A B e f : ℝ) : Prop extends View X Y p r v where
  toAxial : Axial X Y A B e
  safe : 0 ≤ f
  extra : X ≤ 522/1000 → 6/100 < Y →
    82/100*(77/1000+rate*(1-2*X)) ≤ e+rate*(X+B-1)+f

theorem scene {q t u : Square} {b c : Bool} (h : Ridge q t u b c) :
    Scene q.a q.b (pivot h).a (pivot h).b (-theta h) (A h) (B h) (eps h) (F h) :=
  ⟨view h,h.axial,excess_nonneg h,fun hx hy => (h.excess hx hy).1⟩

theorem tighter_rate : 171124/100000 ≤ rate ∧ rate ≤ 171125/100000 := by
  unfold rate tick turnUnit
  push_cast
  constructor <;> linarith only [pi_gt_d20,pi_lt_d20]

theorem cosine_bound {t : ℝ} (ht : 0 ≤ t) :
    t^2/2-t^4/24 ≤ 1-cos t := by
  have h₀ : 0 ≤ t/2 := by linarith only [ht]
  have h₁ := mul_le_mul_of_nonneg_left (sin_ge_sub_cube h₀) ht
  have h₂ := sin_sq_eq_half_sub (t/2)
  rw [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)] at h₂
  linarith only [sq_nonneg (sin (t/2)-t/2),h₁,h₂]

theorem quarter_cos {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ π/4) :
    47/100*t^2 ≤ 1-cos t := by
  have hc : t ≤ 4/5 := by linarith only [hu,pi_lt_d20]
  linarith only [cosine_bound ht,sq_nonneg t,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hc 2) (sq_nonneg t)]

theorem quarter_sin {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ π/4) :
    89/100*t ≤ sin t := by
  have hc : t ≤ 4/5 := by linarith only [hu,pi_lt_d20]
  linarith only [sin_ge_sub_cube ht,ht,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hc 2) ht]

namespace Scene
variable {X Y p r v A B e f w : ℝ}

theorem dichotomy (h : Scene X Y p r v A B e f) :
    gain e B v ≤ v+rate*(X-1/2) ∨
    (0 ≤ -e ∧ -e ≤ π/4 ∧ fee X Y (-e) ≤ B-1/2) := by
  unfold gain
  rcases le_total 0 e with he|he
  · left
    linarith only [mul_le_mul_of_nonneg_left (h.toAxial.nonnegative he) rate_pos.le,
      mul_le_mul_of_nonneg_right rate_bounds.2 he,he]
  rcases h.toAxial.decrease he with hd|hd
  · left
    linarith only [mul_le_mul_of_nonneg_left hd rate_pos.le,
      mul_le_mul_of_nonpos_right rate_bounds.1 he,he]
  exact .inr ⟨neg_nonneg.mpr he,by linarith only [h.toAxial.le],hd⟩

theorem coarse (h : Scene X Y p r v A B e f) {x y : ℝ}
    (hx : X ≤ x) (hy : y ≤ Y) (hl : -(1/5) ≤ y)
    (hw : 0 ≤ w) (hu : w ≤ π/4) :
    rate*(y+1/2)*(w-w^3/6) - rate*(x-1/2)*(1-47/100*w^2) ≤ rate*fee X Y w := by
  have hs := sin_nonneg_of_nonneg_of_le_pi hw (by linarith only [hu,pi_pos])
  have hc := cos_nonneg_of_mem_Icc (show w ∈ Set.Icc (-(π/2)) (π/2) from
    ⟨by linarith only [hw,pi_pos],by linarith only [hu,pi_pos]⟩)
  have ht : (y+1/2)*(w-w^3/6)-(x-1/2)*(1-47/100*w^2) ≤ fee X Y w := by
    unfold fee
    linarith only [mul_le_mul_of_nonneg_right hx hc,mul_le_mul_of_nonneg_right hy hs,
      mul_le_mul_of_nonneg_left (sin_ge_sub_cube hw) (by linarith only [hl] : 0 ≤ y+1/2),
      mul_le_mul_of_nonneg_left (quarter_cos hw hu) (by linarith only [hx,h.x] : 0 ≤ x-1/2)]
  linarith only [mul_le_mul_of_nonneg_left ht rate_pos.le]

theorem global (h : Scene X Y p r v A B e f) : gain e B v ≤ v+625/1000 := by
  rcases h.dichotomy with hh|⟨he,h₁,h₂⟩
  · linarith only [hh,mul_le_mul_of_nonneg_left h.hi rate_pos.le,rate_bounds.2]
  have h₃ : -e ≤ 786/1000 := by linarith only [h₁,pi_lt_d20]
  have h₄ : 0 ≤ 1-47/100*(-e)^2 := by
    linarith only [pow_le_pow_left₀ he h₃ 2]
  have h₅ := h.coarse h.hi h.y le_rfl he h₁
  have h₆ : 89/100*(-e) ≤ -e-(-e)^3/6 := by
    linarith only [he,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he h₃ 2) he]
  unfold gain
  linarith only [h₅,mul_le_mul_of_nonneg_left h₂ rate_pos.le,
    mul_le_mul_of_nonneg_left h₆ rate_pos.le,mul_le_mul_of_nonneg_right rate_bounds.1 he,
    mul_le_mul_of_nonneg_right rate_bounds.2 h₄,h₃,sq_nonneg (-e-786/1000)]

theorem low (h : Scene X Y p r v A B e f) (hy : 12/100 ≤ Y) :
    gain e B v ≤ v+rate*(X-1/2) := by
  rcases h.dichotomy with hh|⟨he,h₁,h₂⟩
  · exact hh
  have hs := quarter_sin he h₁
  have hs' : 0 ≤ sin (-e) := by linarith only [hs,he]
  have hu : 62/100*sin (-e)-(X-1/2) ≤ B-1/2 := by
    unfold fee at h₂
    linarith only [h₂,mul_le_mul_of_nonneg_right hy hs',mul_le_mul_of_nonneg_left
      (cos_le_one (-e)) (sub_nonneg.mpr h.x.le)]
  have h₃ : -e ≤ 58/100 := by linarith only [hu,h.hi,h.toAxial.bmax,hs]
  have h₄ : 943/1000*(-e) ≤ sin (-e) := by
    linarith only [he,sin_ge_sub_cube he,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he h₃ 2) he]
  unfold gain
  linarith only [mul_le_mul_of_nonneg_left hu rate_pos.le,
    mul_le_mul_of_nonneg_left h₄ rate_pos.le,mul_le_mul_of_nonneg_right tighter_rate.1 he,he]

end Scene
end
end ElevenPilot.Badge.Pulse
