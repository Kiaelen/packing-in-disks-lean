module
public import RimOutside
@[expose] public section

/-!
## Recovering the transverse coordinate of the omitted inner anchor

In a narrow chart, the two adjacent inner centers see the third center
at a controlled angle. In the frame of the omitted anchor Q the angle
to the frame of U is -π/2-a. When Q.b is small three of the separating
axes are unavailable. The fourth yields a lower bound on Q.b.
-/
namespace ElevenPilot.Clearing
open Real Twelve Pressure
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

structure Close (F : Fin 8 → Square) : Prop where
  tx : 45/100 ≤ (F 0).a
  tX : (F 0).a ≤ 50/100
  ty : (F 0).b ≤ -52/100
  gX : (F 6).a ≤ 155/100
  gy : 36/100 ≤ (F 6).b
  uy : -1/100 ≤ (F 7).b
  uY : (F 7).b ≤ 8/100
  low : tick (-31744) ≤ (F 7).θ-origin F
  high : (F 7).θ-origin F ≤ tick (-27648)
  p : -5/100 ≤ π+(F 0).θ-(F 6).θ
  P : π+(F 0).θ-(F 6).θ ≤ 2/100

namespace Nearby
variable {u q : Square} {a : ℝ} {F : Fin 8 → Square}

private theorem from_anchor (hp : 0 ≤ a) (hl : a ≤ 57/100)
    (hq : 49/100 ≤ q.a) (hQ : q.a ≤ 575/1000)
    (hy : 0 ≤ q.b) (hY : q.b ≤ 284/1000)
    (hu : InnerBounds u) (hr : -1/100 ≤ u.b) (hR : u.b ≤ 8/100)
    (ed : ∀ p, q.inside p → ¬u.inside p) (eq : u.θ-q.θ=-a-π/2) :
    (1+cos a+sin a)/2 ≤ u.a+sin a*q.a+cos a*q.b := by
  have hc : 0 ≤ cos a := by
    nlinarith only [hp,hl,one_sub_sq_div_two_le_cos (x:=a)]
  have hs := sin_nonneg_of_nonneg_of_le_pi hp (by linarith only [hl,pi_gt_d20])
  have h₀ := tax_min a
  rw [abs_of_nonneg hc,abs_of_nonneg hs] at h₀
  have hc' := cos_le_one a
  have hs' := (sin_le hp).trans hl
  have hx : 0 ≤ q.a := by linarith only [hq]
  have hx' : 0 ≤ u.a := by linarith only [hu.low]
  have h₁ : 0 ≤ sin a*u.a ∧ sin a*u.a ≤ 57/100*(65701/100000) :=
    ⟨mul_nonneg hs hx',mul_le_mul hs' hu.high.le hx' (by norm_num)⟩
  have h₂ : -1/100 ≤ cos a*u.b ∧ cos a*u.b ≤ 8/100 := by
    constructor <;> linarith only [hc',mul_le_mul_of_nonneg_left hr hc,mul_le_mul_of_nonneg_left hR hc]
  have h₃ : 0 ≤ cos a*u.a ∧ cos a*u.a ≤ 65701/100000 :=
    ⟨mul_nonneg hc hx',(mul_le_of_le_one_left hx' hc').trans hu.high.le⟩
  have h₄ : -1/100 ≤ sin a*u.b ∧ sin a*u.b ≤ 57/100*(8/100) := by
    constructor <;> linarith only [hs',mul_le_mul_of_nonneg_left hr hs,mul_le_mul_of_nonneg_left hR hs]
  have h₅ : 0 ≤ cos a*q.a ∧ cos a*q.a ≤ 575/1000 :=
    ⟨mul_nonneg hc hx,(mul_le_of_le_one_left hx hc').trans hQ⟩
  have h₆ : 0 ≤ sin a*q.b ∧ sin a*q.b ≤ 284/1000 :=
    ⟨mul_nonneg hs hy,(mul_le_of_le_one_left hy (sin_le_one a)).trans hY⟩
  have e := Three.sat ed
  dsimp only at e
  rw [eq,cos_sub_pi_div_two,sin_sub_pi_div_two,cos_neg,sin_neg,abs_neg,abs_neg,
    abs_of_nonneg hs,abs_of_nonneg hc] at e
  rcases e with k|k|k|k
  · rcases le_abs.mp k with k|k <;> linarith only [k,h₁,h₂,hq,hQ,h₀]
  · rcases le_abs.mp k with k|k <;> linarith only [k,h₃,h₄,hy,hY,h₀]
  · rcases le_abs.mp k with k|k <;> linarith only [k,h₀,mul_nonneg hs hx,mul_nonneg hc hy,hx']
  · rcases le_abs.mp k with k|k <;> linarith only [k,h₅,h₆,hr,hR,h₀]

theorem transverse (hp : 0 ≤ a) (hl : a ≤ 57/100)
    (hq : 49/100 ≤ q.a) (hQ : q.a ≤ 575/1000) (hy : 0 ≤ q.b)
    (hu : InnerBounds u) (hr : -1/100 ≤ u.b) (hR : u.b ≤ 8/100)
    (ed : ∀ p, q.inside p → ¬u.inside p) (eq : u.θ-q.θ=-a-π/2) :
    26/100 ≤ q.b ∧ (a ≤ 54/100 → q.a ≤ 55/100 → 284/1000 ≤ q.b) := by
  rcases le_total (284/1000) q.b with hh|hh
  · exact ⟨by linarith only [hh],fun _ _ => hh⟩
  have he := from_anchor hp hl hq hQ hy hh hu hr hR ed eq
  have hc : 0 ≤ cos a := by
    nlinarith only [hp,hl,one_sub_sq_div_two_le_cos (x:=a)]
  have hs := sin_nonneg_of_nonneg_of_le_pi hp (by linarith only [hl,pi_gt_d20])
  have h := one_sub_sq_div_two_le_cos (x:=a)
  constructor
  · by_contra! v
    linarith only [he,hu.high,mul_le_mul_of_nonneg_left v.le hc,
      mul_le_mul_of_nonneg_left hQ hs,(sin_le hp).trans hl,h,pow_le_pow_left₀ hp hl 2]
  · intro ha hb
    linarith only [he,hu.high,mul_le_mul_of_nonneg_left hh hc,
      mul_le_mul_of_nonneg_left hb hs,(sin_le hp).trans ha,h,pow_le_pow_left₀ hp ha 2]

theorem angle (h : Close F) {e : ℝ} (he : e=π+(F 0).θ-q.θ)
    (hu : e ≤ 7/100) :
    0 ≤ q.θ-(F 7).θ-π/2 ∧ q.θ-(F 7).θ-π/2 ≤ 49/100-e := by
  have hh := h.high
  have ll := h.low
  norm_num [origin,tick,turnUnit] at hh ll
  have h₁ := mul_le_mul_of_nonneg_left (add_le_add_left h.tx (1/2)) rate_pos.le
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add_left h.tX (1/2)) rate_pos.le
  constructor <;> linarith only [hh,ll,he,hu,h₁,h₂,pi_gt_d20,pi_lt_d20,
    rate_bounds.1,rate_bounds.2]

end Nearby
end
end ElevenPilot.Clearing
