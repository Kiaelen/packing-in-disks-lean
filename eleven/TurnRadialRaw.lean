module
public import TurnArithmetic
@[expose] public section

/-! ## Integer decoding on the radial wall

For an edge-facing radial square the supporting corner has signed
coordinates (a,−1/2). If n=(c,s) is the incoming unit normal, then
t=ac−s/2 and b=as+c/2. We recover b by a nonnegative square root
and rotate back to enclose both c and s. -/
namespace ElevenPilot.Turn
open Real
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2048

abbrev H : ℝ := 5000000000

private theorem recover {t z : ℤ} {T B : ℝ}
    (ht : |(t:ℝ)| ≤ 11570000000) (hT : |T-t| ≤ 1)
    (hB : 4000000000 ≤ B) (hz : (z:ℝ) = T^2+B^2) :
    |(root (z-t*t):ℝ)-B| ≤ 8 := by
  have hT' : |T+t| ≤ 24000000000 := by
    rw [abs_le] at ht hT ⊢
    constructor <;> linarith only [ht,hT]
  have hsq := abs_le.mp (mul_bound hT hT')
  have hv : 0 ≤ ((z-t*t:ℤ):ℝ) := by
    push_cast
    nlinarith only [hz,hsq.1,hB]
  obtain ⟨hr,h₁,h₂⟩ := root_bounds hv
  push_cast at h₁ h₂
  rw [abs_le]
  constructor
  · by_contra! h
    have h₃ := mul_lt_mul_of_pos_right
      (show (root (z-t*t):ℝ)+1-B < -7 by linarith only [h])
      (show 0 < (root (z-t*t):ℝ)+1+B by linarith only [hr,hB])
    linarith only [h₃,h₂,hz,hr,hB,hsq.1]
  · by_contra! h
    have h₃ := mul_lt_mul_of_pos_right h
      (show 0 < (root (z-t*t):ℝ)+B by linarith only [hr,hB])
    linarith only [h₃,h₁,hz,hr,hB,hsq.2]

private theorem quotient {N z : ℤ} {x : ℝ} (hz : (100000000000000000000:ℝ) ≤ z)
    (he : |(N:ℝ)-z*x| ≤ 220000000000) :
    |((N*scale/z:ℤ):ℝ)-D*x| ≤ 40 := by
  have hz' : 0 < (z:ℝ) := by linarith only [hz]
  have hz'' : 0 < z := by exact_mod_cast hz'
  have h₁ : ((N*scale/z:ℤ):ℝ)*z ≤ N*D := by
    unfold D
    exact_mod_cast Int.ediv_mul_le (N*scale) hz''.ne'
  have h₂ : (N:ℝ)*D < (((N*scale/z:ℤ):ℝ)+1)*z := by
    unfold D
    exact_mod_cast (Int.ediv_lt_iff_lt_mul hz'').mp (Int.lt_succ_self _)
  rw [abs_le] at he ⊢
  constructor
  · apply (mul_le_mul_iff_left₀ hz').mp
    unfold D at *
    linarith only [hz,he.1,h₂]
  · apply (mul_le_mul_iff_left₀ hz').mp
    unfold D at *
    linarith only [hz,he.2,h₁]

theorem decode {t a : ℤ} {c s : ℝ}
    (ht : |(t:ℝ)| ≤ 11570000000) (ha : (10000000000:ℝ) ≤ a)
    (ha' : (a:ℝ) ≤ 22000000000)
    (hu : s^2+c^2=1) (hT : |(a:ℝ)*c-H*s-t| ≤ 1)
    (hB : 4000000000 ≤ (a:ℝ)*s+H*c) :
    let z := a*a+half*half
    let b := root (z-t*t)
    |(((a*t+half*b)*scale/z:ℤ):ℝ)-D*c| ≤ 40 ∧
      |(((a*b-half*t)*scale/z:ℤ):ℝ)-D*s| ≤ 40 := by
  intro z b
  let T := (a:ℝ)*c-H*s
  let B := (a:ℝ)*s+H*c
  have he : (z:ℝ) = (a:ℝ)*a+H*H := by unfold z H half; push_cast; norm_num
  have hz : (z:ℝ) = T^2+B^2 := by
    rw [he]
    unfold T B
    linear_combination -((a:ℝ)^2+H^2)*hu
  have hz' : (100000000000000000000:ℝ) ≤ z := by
    rw [he]
    unfold H
    nlinarith only [ha]
  have hb : |(b:ℝ)-B| ≤ 8 := recover ht hT hB hz
  have aa : |(a:ℝ)| ≤ 22000000000 := abs_le.mpr ⟨by linarith only [ha],ha'⟩
  have h₁ := abs_le.mp (mul_bound aa hT)
  have h₂ := abs_le.mp (mul_bound aa hb)
  rw [abs_le] at hT hb
  constructor
  · apply quotient hz'
    rw [he,abs_le]
    unfold half
    push_cast
    unfold B at hb
    unfold H at *
    constructor <;> linarith only [h₁,hb]
  · apply quotient hz'
    rw [he,abs_le]
    unfold half
    push_cast
    unfold B at h₂
    unfold H at *
    constructor <;> linarith only [h₂,hT]

end
end ElevenPilot.Turn
