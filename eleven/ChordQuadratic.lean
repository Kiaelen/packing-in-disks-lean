module
public import ChordTrig

@[expose] public section

/-! ## Checking the two pure coefficients and the mixed coefficient exactly -/
namespace ElevenPilot.Chord
open Twelve Twelve.Three Real
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192

def lin (k h t : ℤ) : ℤ := min 0
  (5000000000000*tLow k-10000000*(4401796+t*t)*cHigh k+200000*t*h)

def bil (k h : ℤ) := h*(if h<0 then tHigh k else tLow k)

def quad (k h j g t : ℤ) : Bool :=
  let x := lin k h t
  let y := lin j g t
  decide (0≤k ∧ k≤2880 ∧ 0≤j ∧ j≤2880 ∧ 1550≤t ∧
    0<bil k h+1000000000000000000*t+x ∧
    0<bil j g+1000000000000000000*t+y ∧
    0≤bil j h+bil k g+20000000000*t*cosLow (j-k).natAbs + x + y)

private theorem bil_bound {k h : ℤ} {a : ℝ} (hl : 0≤k) (hu : k≤2880)
    (hh : (h:ℝ) ≤ 10000000000000*a) :
    (bil k h:ℝ) ≤ 10^21*a*(cos (degrees k)+sin (degrees k)) := by
  obtain ⟨_,_,h1,h2,h3,h4⟩ := quick hl hu
  have he : 0 ≤ cos (degrees k)+sin (degrees k) := add_nonneg
    (cos_nonneg_of_mem_Icc ⟨by linarith only [h3,pi_pos],h4⟩)
    (sin_nonneg_of_nonneg_of_le_pi h3 (by linarith only [h4,pi_pos]))
  have h5 := mul_le_mul_of_nonneg_right hh he
  unfold bil
  split
  · next hn =>
    push_cast
    linarith only [h5,mul_le_mul_of_nonpos_left h2 ((Int.cast_lt_zero.mpr hn).le)]
  · next hn =>
    push_cast
    linarith only [h5,mul_le_mul_of_nonneg_left h1 (Int.cast_nonneg (le_of_not_gt hn))]

private theorem end_checked {k h t : ℤ} {a : ℝ} (hl : 0≤k) (hu : k≤2880)
    (ht : 1550≤t) (hh : (h:ℝ) ≤ 10000000000000*a)
    (test : 0<bil k h+1000000000000000000*t+lin k h t) :
    End (t/1000) a (degrees k) ((lin k h t:ℝ)/10^21) := by
  obtain ⟨_,hc,hlow,_,_,_⟩ := quick hl hu
  constructor
  · exact div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr (min_le_left _ _)) (by norm_num)
  · have lim : (lin k h t:ℝ) ≤
        ((5000000000000*tLow k-10000000*(4401796+t*t)*cHigh k+200000*t*h:ℤ):ℝ) :=
      Int.cast_le.mpr (min_le_right _ _)
    have ht' := Int.cast_le (R:=ℝ) |>.mpr ht
    push_cast at lim ht'
    have hp : 0 ≤ 4401796+(t:ℝ)*t := by nlinarith only [sq_nonneg (t:ℝ)]
    unfold linear K
    linarith only [lim,hlow,mul_le_mul_of_nonneg_left hc hp,
      mul_le_mul_of_nonneg_left hh (show 0 ≤ (t:ℝ) by linarith only [ht'])]
  · have h0 := Int.cast_lt (R:=ℝ) |>.mpr test
    push_cast at h0
    linarith only [h0,bil_bound hl hu hh]

theorem quad_sound {k h j g t : ℤ} {a b v z n p q : ℝ}
    (ha : (h:ℝ) ≤ 10000000000000*a) (hb : (g:ℝ) ≤ 10000000000000*b)
    (mix : Blend (degrees k) n (degrees j) p q)
    (he : v=p*a+q*b) (hz : v≤z) (hn : 0≤n) (hu : n≤π/2)
    (bad : Profile z n) (ok : quad k h j g t=true) : False := by
  simp only [quad,decide_eq_true_eq] at ok
  obtain ⟨kl,ku,jl,ju,ht,h1,h2,h3⟩ := ok
  have le := Int.cast_le (R:=ℝ) |>.mpr ht
  push_cast at le
  have tl : 155/100 ≤ (t:ℝ)/1000 := by linarith only [le]
  refine profile tl mix (end_checked kl ku ht ha h1)
    (end_checked jl ju ht hb h2) ?_ he hz hn hu bad
  have h0 := Int.cast_le (R:=ℝ) |>.mpr h3
  have hc := (cos_window (k:=j-k) (by omega)).1
  rw [degrees_sub] at hc
  push_cast at h0
  have ht' := mul_le_mul_of_nonneg_left hc (show 0 ≤ (t:ℝ) by linarith only [le])
  linarith only [h0,ht',bil_bound jl ju ha,bil_bound kl ku hb]

end
end ElevenPilot.Chord
