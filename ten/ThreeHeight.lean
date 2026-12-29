module

public import ThreeBoxes
public import ThreeWall

@[expose] public section

/-! ## Lower bounds on heights over coordinate and angular boxes -/
namespace Twelve.Three
open Real

def lowHeight (w : Cell) (l u : ℕ) : ℤ :=
  let x := w.a+50000
  let y := w.b+50000
  if 0 ≤ x ∨ 0 ≤ y then min (lowForm x y l) (lowForm x y u)
  else x*cosHigh l + y*sinHigh u

private theorem fixed_bound (x y : ℤ) {l u : ℕ} {t : ℝ}
    (ht : (l:ℝ)*unit ≤ t ∧ t ≤ u*unit) (hu : u ≤ 2880) :
    ((if 0 ≤ x ∨ 0 ≤ y then min (lowForm x y l) (lowForm x y u)
       else x*cosHigh l + y*sinHigh u : ℤ) : ℝ) ≤
    10^8*((x:ℝ)*cos t+(y:ℝ)*sin t) := by
  have hl : l ≤ 2880 := by
    have hh := (mul_le_mul_iff_left₀ unit_pos).mp (ht.1.trans ht.2)
    exact (Nat.cast_le.mp hh).trans hu
  have h0 := mul_nonneg (Nat.cast_nonneg (α:=ℝ) l) unit_pos.le
  have hp := angle_limit hu
  split
  · next h =>
    rw [Int.cast_min]
    have hh : 0 ≤ (x:ℝ) ∨ 0 ≤ (y:ℝ) := h.imp (fun a => Int.cast_nonneg a)
      (fun a => Int.cast_nonneg a)
    have hh' : min (lowForm x y l : ℝ) (lowForm x y u : ℝ) / 10^8 ≤
        (x:ℝ)*cos t + (y:ℝ)*sin t := by
      refine form_lower ⟨h0,ht.1,ht.2,hp⟩ ?_ ?_ hh
      · rw [div_le_iff₀ (by norm_num),mul_comm _ ((10:ℝ)^8)]
        exact (min_le_left _ _).trans (lowForm_le _ _ _ hl)
      · rw [div_le_iff₀ (by norm_num),mul_comm _ ((10:ℝ)^8)]
        exact (min_le_right _ _).trans (lowForm_le _ _ _ hu)
    linarith only [hh']
  · next h =>
    obtain ⟨hx,hy⟩ := not_or.mp h
    have hc := cos_le_cos_of_nonneg_of_le_pi h0 (by linarith only [ht.2,hp,pi_pos]) ht.1
    have hs := sin_le_sin_of_le_of_le_pi_div_two (by linarith only [h0,ht.1,pi_pos]) hp ht.2
    have ex := (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 10^8)).trans (le_cosHigh _ hl)
    have ey := (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 10^8)).trans (le_sinHigh _ hu)
    rw [Int.cast_add,Int.cast_mul,Int.cast_mul]
    linarith only [mul_le_mul_of_nonpos_left ex (Int.cast_nonpos.mpr (not_le.mp hx).le),
      mul_le_mul_of_nonpos_left ey (Int.cast_nonpos.mpr (not_le.mp hy).le)]

theorem lowHeight_le {w : Cell} {q : Square} {l u : ℕ} {t : ℝ} (hq : Fits w q)
    (ht : (l:ℝ)*unit ≤ t ∧ t ≤ u*unit) (hu : u ≤ 2880) :
    (lowHeight w l u : ℝ) ≤ 10^13 * Height q t := by
  have h0 := (mul_nonneg (Nat.cast_nonneg (α:=ℝ) l) unit_pos.le).trans ht.1
  have hp := ht.2.trans (angle_limit hu)
  have hc := cos_nonneg_of_mem_Icc (show t ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith [pi_pos],hp⟩)
  have hs := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
  refine (fixed_bound (w.a+50000) (w.b+50000) ht hu).trans ?_
  rw [Height,abs_of_nonneg hc,abs_of_nonneg hs]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hq.1 hc,mul_le_mul_of_nonneg_right hq.2.1 hs]

end Twelve.Three
