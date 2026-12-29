module

public import TenArcTrig

@[expose] public section

/-!
# Sector decomposition at the ten-square test radius
-/
namespace Twelve.TenArc
open Real Ten
noncomputable section

def hi (x y : ℝ) : ℝ := min (π/2-S (x-1/2)) (S (y+1/2))
def lo (x y : ℝ) : ℝ :=
  if r ≤ x+1/2 then S (y-1/2) else max (π/2-S (x+1/2)) (S (y-1/2))

theorem width_of_nonneg {t : ℝ} (ht : 0 ≤ t) : width r t = S t :=
  max_eq_left (S_nonneg ht)

theorem width_of_nonpos {t : ℝ} (ht : t ≤ 0) : width r t = 0 :=
  max_eq_right (S_nonpos ht)

/-- The upper-right corner of this test rectangle is inside the circle. -/
theorem first_sum (A B : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B) (h : A^2+B^2 ≤ r^2) :
    S A ≤ π/2 - S B := by
  have hh : A ≤ r := by nlinarith [r_pos,sq_nonneg B]
  have hg : B ≤ r := by nlinarith [r_pos,sq_nonneg A]
  have hC : A ≤ C B := by
    apply (sq_le_sq₀ ha (C_nonneg B)).mp
    rw [C_sq (by linarith [r_pos]) hg]
    linarith
  unfold S at *
  rw [arcsin_le_iff_le_sin ⟨(by rw [le_div_iff₀ r_pos]; linarith [r_pos]),
      (div_le_one r_pos).mpr hh⟩
      ⟨by linarith [arcsin_le_pi_div_two (B/r), pi_pos],
        by linarith [arcsin_nonneg.mpr (div_nonneg hb r_pos.le)]⟩,
      sin_pi_div_two_sub, div_le_iff₀ r_pos, mul_comm]
  exact hC

theorem sector_lb (x y : ℝ) :
    upperEnd r x y - lower r x y ≤ sector r x y := by
  rw [sector_value r_pos]
  exact le_max_left _ _

theorem sector_ge (x y : ℝ) : 0 ≤ sector r x y := by
  rw [sector_value r_pos]
  exact le_max_right _ _

theorem sector_sum (x y : ℝ) :
    sector r x y + sector r (-y) x ≤ angular ⟨x,y,0⟩ r := by
  rw [quarters]
  dsimp only
  linarith only [sector_ge y (-x),sector_ge (-x) (-y)]

theorem angular_bound (x y : ℝ) (hx : 1/2 ≤ x) (hy : 0 ≤ y)
    (hup : x ≤ 8/5) (h : x+1/2 < r → 1/2 ≤ y) :
    hi x y - lo x y ≤ angular ⟨x,y,0⟩ r := by
  apply le_trans _ (sector_sum x y)
  have he : upperEnd r x y = hi x y := by
    rw [upperEnd,width_of_nonneg (by linarith : 0 ≤ x-1/2),
      width_of_nonneg (by linarith : 0 ≤ y+1/2),hi]
  have hq := sector_lb x y
  rw [he,lower,width_of_nonneg (by linarith : 0 ≤ x+1/2)] at hq
  by_cases hb : r ≤ x+1/2
  · rw [lo,ite_eq_left hb]
    have hs := S_saturated hb
    rw [hs,sub_self,max_eq_right (width_mem _ _).1] at hq
    rcases le_total (1/2) y with hc|hc
    · rw [width_of_nonneg (by linarith : 0 ≤ y-1/2)] at hq
      linarith only [hq,sector_ge (-y) x]
    rw [width_of_nonpos (by linarith : y-1/2 ≤ 0),sub_zero] at hq
    have ha := first_sum (x-1/2) (-y+1/2) (by linarith) (by linarith) (by
      have ha' : (x-1/2)^2 ≤ (11/10:ℝ)^2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) _
      have hb' : (-y+1/2)^2 ≤ (1/2:ℝ)^2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) _
      linarith [r_sq,u_bounds.2.1])
    have hp := sector_lb (-y) x
    rw [upperEnd,lower,width_of_nonpos (by linarith : -y-1/2 ≤ 0),
      width_of_nonneg (by linarith : 0 ≤ x+1/2),
      width_of_nonneg (by linarith : 0 ≤ -y+1/2),
      width_of_nonneg (by linarith : 0 ≤ x-1/2),hs,sub_zero,min_self,max_eq_left ha,
      show -y+1/2 = -(y-1/2) by ring, S_neg] at hp
    linarith only [hp,hq]
  · have hh := h (lt_of_not_ge hb)
    rw [lo,ite_eq_right hb]
    rw [width_of_nonneg (by linarith : 0 ≤ y-1/2)] at hq
    linarith only [hq,sector_ge (-y) x]

end
end Twelve.TenArc
