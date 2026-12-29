module
public import RimMiddle2
@[expose] public section

/-!
# The two end squares in one angular frame

Keeping the price from the forward starter at the first site avoids
losing the uncertainty in the sum of clocks. At the last site the two
affine inequalities already give the required distance from the origin.
-/
namespace ElevenPilot.Pressure.Rim
open Real Twelve StarterPanel
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {o : Square} {z : ℝ}

theorem Seven.cap (h : Seven o z) : 169/100 ≤ o.a + o.b/2 := by
  have h₀ := mul_le_mul_of_nonneg_right rate_bounds.1 (by linarith only [h.y] : 0 ≤ o.b)
  apply (mul_le_mul_iff_right₀ rate_pos).mp
  have h₁ : rate * (169/100) ≤ tick 150500 + 83/100*(3975295/10000000) := by
    norm_num [rate,tick,turnUnit]
    linarith only [pi_lt_d20]
  have h₂ : tick 150500=tick 83820+tick 16480+rate/2 := by
    norm_num [tick,rate]; ring
  rw [h₂] at h₁
  linarith only [h₀,h₁,h.incoming,h.outgoing,h.y]

theorem Seven.radial (h : Seven o z) : (151/100:ℝ)^2 ≤ o.a^2 + o.b^2 := by
  have hh := pow_le_pow_left₀ (by norm_num) h.cap 2
  linarith only [hh,sq_nonneg (o.a-2*o.b)]

theorem Seven.lower (h : Seven o z) : tick 103220 ≤ o.θ-z+tick 49152*o.b := by
  have h₀ : 83/100 ≤ tick 49152 := by
    norm_num [tick,turnUnit]
    linarith only [pi_gt_d20]
  have h₁ : tick 103220 ≤ tick 83820 + 83/100*(3975295/10000000) +
      (tick 49152-83/100)*(12/100) := by
    norm_num [tick,turnUnit]
    linarith only [pi_lt_d20]
  linarith only [h₁,h.incoming,mul_le_mul_of_nonneg_left h.y (sub_nonneg.mpr h₀)]

theorem Seven.upper (h : Seven o z) (hf : o.far ≤ R^2) :
    o.θ-z+tick 49152*o.b ≤ tick 106024 := by
  rw [Square.far,abs_of_nonneg (by linarith only [h.x] : 0 ≤ o.a),
    abs_of_nonneg (by linarith only [h.y] : 0 ≤ o.b),R] at hf
  have h₀ : 100400*(o.a+1/2)+49152*(o.b+1/2) ≤ 247480 := by
    by_contra! hn
    have hh := pow_lt_pow_left₀ hn (by norm_num) (by decide : 2≠0)
    linarith only [hf,hh,sq_nonneg (49152*(o.a+1/2)-100400*(o.b+1/2))]
  have h₁ := h.outgoing
  norm_num [rate,tick] at h₁ ⊢
  linarith only [h₁,mul_le_mul_of_nonneg_right h₀ turnUnit_pos.le]

namespace Track
variable {q t : Square} {w : ℝ}

theorem first (h : Band t q 6)
    (ht : Lead (Ledger.price Soft233.table.terms) t z)
    (sum : π ≤ t.θ+z+w+tick 167840)
    (e : EndView Soft233.table Out233.table (mirror (h.site 0)) w false) :
    First (h.site 0) (t.θ+z) := by
  have e' : EndView Soft233.table Out233.table (mirror (h.site 0))
      (-(t.θ+z)+tick 16480) false := by
    constructor
    · obtain ⟨j,a,r,hj,hr,hi,ha,hb⟩ := e.first
      refine ⟨j,a,r,hj,hr,hi,ha,?_⟩
      have hl : -(t.θ+z)+tick 16480 ≤ w := by
        norm_num [tick,turnUnit] at sum ⊢
        linarith only [sum]
      linarith only [hb,hl]
    · obtain ⟨b,y,p⟩ := starter h.left (h.norm 0) (h.outer 0) (h.before 0)
      have hp := ht (h.norm 0) (h.outer 0) (h.far 0) p (h.range 0).1
      rw [show mirror (mirror (h.site 0))=h.site 0 by simp only [mirror,neg_neg]]
      exact ⟨b,y,p.near,p.far,p.enter,by linarith only [hp]⟩
  exact dense2 chart_ok Soft233.checked (h.reflect.norm 5) (h.reflect.outer 5)
    (h.reflect.far 5) e' (initial (h.reflect.norm 5) (h.reflect.outer 5) (h.reflect.far 5))
    originChecked radial2

end Track
end
end ElevenPilot.Pressure.Rim
