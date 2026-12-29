module
public import TurnCheckDef
@[expose] public section
namespace ElevenPilot.Turn
open Real
noncomputable section
set_option maxHeartbeats 1200000

abbrev rr : ℝ := 221386685/10^8
abbrev D : ℝ := 10000000000

theorem root_bounds {v : ℤ} (hv : 0 ≤ (v:ℝ)) :
    0 ≤ (root v : ℝ) ∧ (root v:ℝ)^2 ≤ v ∧ (v:ℝ) < ((root v:ℝ)+1)^2 := by
  have h : 0 ≤ v := by exact_mod_cast hv
  have hv' : (v.toNat:ℝ) = v := by exact_mod_cast Int.toNat_of_nonneg h
  have h₁ : (↑v.toNat.sqrt:ℝ)^2 ≤ v.toNat := by exact_mod_cast Nat.sqrt_le' _
  have h₂ : (v.toNat:ℝ) < ((↑v.toNat.sqrt:ℝ)+1)^2 := by
    exact_mod_cast Nat.lt_succ_sqrt' _
  rw [hv'] at h₁ h₂
  simp only [root,Int.ofNat_eq_natCast,Int.cast_natCast]
  exact ⟨by positivity,h₁,h₂⟩

theorem root_fit {v : ℤ} {x : ℝ} (hx : 0 ≤ x) (h : (v:ℝ) = x^2) :
    (root v:ℝ) ≤ x ∧ x < (root v:ℝ)+1 := by
  obtain ⟨hr,h₁,h₂⟩ := root_bounds (v:=v) (by rw [h]; positivity)
  rw [h] at h₁ h₂
  exact ⟨(sq_le_sq₀ hr hx).mp h₁,(sq_lt_sq₀ hx (by positivity)).mp h₂⟩

theorem mul_bound {x y x₀ y₀ : ℝ} (hx : |x| ≤ x₀) (hy : |y| ≤ y₀) :
    |x*y| ≤ x₀*y₀ := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem turnUnit_le {k : ℕ} (hk : k ≤ 184320) : k*turnUnit ≤ π := by
  have h : (k:ℝ) ≤ 184320 := by exact_mod_cast hk
  unfold turnUnit
  linarith only [mul_le_mul_of_nonneg_right h pi_pos.le]

theorem ref_trig {k : ℕ} (hk : k ≤ 184320) :
    |(((-turnCos k:ℤ):ℝ))-D*cos (π-k*turnUnit)| ≤ 10 ∧
    |(turnSin k:ℝ)-D*sin (π-k*turnUnit)| ≤ 10 := by
  rw [Int.cast_neg,cos_pi_sub,sin_pi_sub]
  constructor
  · rw [show -(turnCos k:ℝ)-D * -cos (k*turnUnit) = -((turnCos k:ℝ)-D*cos (k*turnUnit)) by ring,abs_neg]
    simpa only [show (10:ℝ)^10=D by norm_num [D]] using turnCos_ok hk
  · simpa only [show (10:ℝ)^10=D by norm_num [D]] using turnSin_ok hk

end
end ElevenPilot.Turn
