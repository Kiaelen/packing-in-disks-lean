module

public import ThreeTrig
public import ThreeWall

@[expose] public section

/-! ## A checked integer cutoff for projected support lines -/
namespace Twelve.Three
open Real TenArc

def beyond (h : ℤ) (d : ℕ) : Bool :=
  if 106156*100000000 < h ∨ 2880 < d then true else
    let t : ℤ := if d ≤ 2160 then 130657*cosHigh (d+720) else -130656*sinLow (d-2160)
    decide (t < h ∨ (89600*100000000 ≤ h ∧ 2793*10^23+t*t < (h+10^13)*(h+10^13)))

private theorem signed_projection (d : ℕ) (hd : d ≤ 2880) :
    10^13 * (r*cos ((d:ℝ)*unit+π/8)) ≤
    ((if d ≤ 2160 then 130657*cosHigh (d+720) else -130656*sinLow (d-2160) : ℤ) : ℝ) := by
  split
  · next h =>
    have hu : d+720 ≤ 90*32 := by omega
    have hx := le_cosHigh _ hu
    have he : (↑(d+720:ℕ):ℝ)*unit = (d:ℝ)*unit+π/8 := by unfold unit; push_cast; ring
    rw [←he]
    have hpos : 0 ≤ cos ((↑(d+720:ℕ):ℝ)*unit) := by
      have ht : (↑(d+720:ℕ):ℝ) ≤ 90*32 := by exact_mod_cast hu
      unfold unit
      apply cos_nonneg_of_mem_Icc
      constructor
      · exact le_trans (by linarith [pi_pos]) (by positivity : 0 ≤ (↑(d+720:ℕ):ℝ)*(π/(180*32)))
      · linarith only [mul_le_mul_of_nonneg_right ht pi_pos.le]
    rw [Int.cast_mul,Int.cast_ofNat]
    linarith only [hx,mul_le_mul_of_nonneg_right r_approx.2.le hpos]
  · next h =>
    have hu : d-2160 ≤ 90*32 := by omega
    have hx := sinLow_le _ hu
    have he : (d:ℝ)*unit+π/8 = π/2 + (↑(d-2160:ℕ):ℝ)*unit := by
      rw [Nat.cast_sub (by omega)]
      unfold unit
      push_cast
      ring
    rw [he,cos_add,cos_pi_div_two,sin_pi_div_two,zero_mul,one_mul,zero_sub]
    have hpos : 0 ≤ sin ((↑(d-2160:ℕ):ℝ)*unit) := by
      have ht : (↑(d-2160:ℕ):ℝ) ≤ 90*32 := by exact_mod_cast hu
      unfold unit
      exact sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by linarith only [mul_le_mul_of_nonneg_right ht pi_pos.le,pi_pos])
    have hlo : 130656/100000 ≤ r := by nlinarith only [r_sq,r_pos,u_approx.1]
    rw [Int.cast_mul,Int.cast_neg,Int.cast_ofNat]
    linarith only [hx,mul_le_mul_of_nonneg_right hlo hpos]

private theorem int_reject {h t : ℤ} {x y : ℝ} (hlo : (h:ℝ) ≤ 10^13*x)
    (hhi : x ≤ y) (ht : 10^13*y ≤ t)
    (hu : 896/1000 ≤ x → (x+1)^2 ≤ 2793/1000 + y^2)
    (hw : t < h ∨ (89600*100000000 ≤ h ∧ 2793*10^23+t*t < (h+10^13)*(h+10^13))) : False := by
  rcases hw with hlt | ⟨hh,he⟩
  · have hc : (t:ℝ) < h := by exact_mod_cast hlt
    linarith
  · have hh' : 89600*100000000 ≤ (h:ℝ) := by exact_mod_cast hh
    have he' : 2793*10^23+(t:ℝ)*t < ((h:ℝ)+10^13)*(h+10^13) := by exact_mod_cast he
    have hx : 896/1000 ≤ x := by linarith
    have ht' := pow_le_pow_left₀ (by linarith only [hhi,hx] : 0 ≤ 10^13*y) ht 2
    have hs := pow_le_pow_left₀ (by linarith only [hh'] : 0 ≤ (h:ℝ) + 10^13)
      (by linarith only [hlo] : (h:ℝ) + 10^13 ≤ 10^13 * (x+1)) 2
    linarith only [he',ht',hs,hu hx]

theorem beyond_false {x δ : ℝ} {h : ℤ} {d : ℕ} (hlo : (h:ℝ) ≤ 10^13*x)
    (hd : (d:ℝ)*unit ≤ δ) (hδ : δ ≤ π/2)
    (hb : ∀ e : ℝ, 0 ≤ e → e ≤ δ → Below x e) (hw : beyond h d = true) : False := by
  have he := hb _ (by unfold unit; positivity) hd
  have hd' : d ≤ 2880 := by
    have hp := hd.trans hδ
    unfold unit at hp
    have ht : (d:ℝ) ≤ 2880 := (mul_le_mul_iff_left₀ pi_pos).mp (by linarith only [hp])
    exact_mod_cast ht
  have hh : h ≤ 106156*100000000 := by
    have ht : (h:ℝ) ≤ 106156*100000000 := by linarith only [he.1,hlo]
    exact_mod_cast ht
  rw [beyond,ite_eq_right (not_or.mpr ⟨not_lt.mpr hh,not_lt.mpr hd'⟩)] at hw
  exact int_reject hlo he.2.1 (signed_projection _ hd') he.2.2 (of_decide_eq_true hw)

end Twelve.Three
