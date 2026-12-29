module
public import RimBoost
public import BoostEnds
@[expose] public section

/-! ## The rate four inequality for the two endpoints -/
namespace ElevenPilot.Pressure
open Real Twelve StarterPanel
noncomputable section
set_option maxHeartbeats 2400000

namespace Rim.NearEnd
variable {o q : Square} {z e : ℝ}

private theorem drop (he : 0 ≤ e) (hu : e ≤ 61/100) :
    47/100*e^2 ≤ 1-cos e := by
  have hx : 485/1000*e ≤ sin (e/2) := by
    linarith only [sin_ge_sub_cube (show 0 ≤ e/2 by positivity),he,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he hu 2) he]
  have ht := sin_sq_eq_half_sub (e/2)
  rw [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)] at ht
  linarith only [ht,sq_nonneg e,pow_le_pow_left₀ (by positivity) hx 2]

private theorem along_outer (h : NearEnd o q z) (he : e=q.θ-o.θ)
    (hx : (1+cos e+|sin e|)/2 ≤ o.a-cos e*q.a+sin e*q.b) :
    4*(1+q.a-o.a) ≤ e := by
  obtain ⟨hl,hu,_,hd⟩ := h.control he
  have h₀ := sub_nonneg.mpr (cos_le_one e)
  have h₁ := one_sub_sq_div_two_le_cos (x:=e)
  have h₂ := mul_le_mul_of_nonneg_right h.regular.X h₀
  rcases le_total 0 e with hp|hp
  · have hs := sin_nonneg_of_nonneg_of_le_pi hp (by linarith only [hu,pi_pos,pi_gt_three])
    have hv : 1+q.a-o.a ≤ 158/1000*e+579/1000*e^2 := by
      linarith only [hx,le_abs_self (sin e),mul_le_mul_of_nonneg_right h.regular.Y hs,
        sin_le hp,h₂,h₁]
    have hw : e-rate*(1+q.a-o.a) ≤ 48/1000 := by linarith only [he,h.load]
    have hy := mul_le_mul_of_nonneg_left hv rate_pos.le
    have hy' := mul_le_mul_of_nonneg_right rate_bounds.2
      (show 0 ≤ 158/1000*e+579/1000*e^2 by positivity)
    have hsmall : e ≤ 1/10 := by
      by_contra! hbig
      linarith only [hw,hy,hy',mul_nonneg (sub_nonneg.mpr hbig.le) (sub_nonneg.mpr hu),hp]
    linarith only [hv,hp,mul_le_mul_of_nonneg_right hsmall hp]
  · have hn : 0 ≤ -e := by linarith only [hp]
    have hlim : -e ≤ 56/100 := by linarith only [hl]
    have hs : sin e ≤ 94/100*e := by
      have hh := sin_ge_sub_cube hn
      rw [sin_neg] at hh
      linarith only [hh,hn,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hlim 2) hn]
    have hh := mul_le_mul_of_nonpos_right h.regular.y (by linarith only [hs,hp] : sin e ≤ 0)
    rcases le_total q.a (1/2) with ha|ha
    · linarith only [hh,hx,neg_le_abs (sin e),hs,hp,h₁,
        mul_le_mul_of_nonneg_right ha h₀,mul_le_mul_of_nonneg_right hlim hn]
    · have hshort : -e ≤ 35/100 := by linarith only [ha,hd,h.site.y]
      linarith only [hh,hx,neg_le_abs (sin e),hs,hp,h₁,h₂,mul_le_mul_of_nonneg_right hshort hn]

private theorem along_anchor (h : NearEnd o q z) (he : e=q.θ-o.θ)
    (hx : (1+cos e+|sin e|)/2 ≤ cos e*o.a+sin e*o.b-q.a) :
    4*(1+q.a-o.a) ≤ e := by
  obtain ⟨hl,hu,_⟩ := h.control he
  have h₁ := sub_nonneg.mpr (cos_le_one e)
  have h₂ := mul_le_mul_of_nonneg_right h.site.x h₁
  rcases le_total 0 e with hp|hp
  · have hs := sin_nonneg_of_nonneg_of_le_pi hp (by linarith only [hu,pi_gt_three])
    rcases le_total o.b (1/2) with hb|hb
    · linarith only [h₁,h₂,hx,hp,le_abs_self (sin e),mul_le_mul_of_nonneg_right hb hs]
    have ht : 1+q.a-o.a ≤ (o.b-1/2)*e-376/1000*e^2 := by
      linarith only [h₂,hx,le_abs_self (sin e),drop hp hu,
        mul_le_mul_of_nonneg_left (sin_le hp) (sub_nonneg.mpr hb)]
    rcases le_total (o.b-3/4) (376/1000*e) with h₃|h₃
    · linarith only [ht,mul_le_mul_of_nonneg_right h₃ hp]
    have hk := mul_le_mul_of_nonneg_right h₃ (by linarith only [hu] : 0 ≤ 68/100-e)
    rcases hp.eq_or_lt with hz|hz
    · rw [←hz] at ht ⊢
      linarith only [ht]
    · linarith only [ht,hk,h.wall_linear.2,h.left,hz]
  · have hn : 0 ≤ -e := by linarith only [hp]
    have hlim : -e ≤ 56/100 := by linarith only [hl]
    have hs : sin e ≤ 94/100*e := by
      have hh := sin_ge_sub_cube hn
      rw [sin_neg] at hh
      linarith only [hh,hn,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hlim 2) hn]
    have hh := mul_le_mul_of_nonpos_right h.site.y (by linarith only [hs,hp] : sin e ≤ 0)
    linarith only [hh,hx,neg_le_abs (sin e),hs,hp,h₁,h₂]

theorem strong (h : NearEnd o q z) (hp : ∀ p, o.inside p → ¬q.inside p) :
    4*(1+q.a-o.a) ≤ q.θ-o.θ := by
  rcases h.radial rfl hp with hx|hx
  · exact along_outer h rfl hx
  · exact along_anchor h rfl hx

end Rim.NearEnd

namespace Boost
variable {g q t : Square} {e z : ℝ}

theorem Ends.prices4 (h : Ends q t e) (hg : Rim.Seven g z) (hf : g.far ≤ R^2)
    (he : e+(q.θ-g.θ)=π-rate*(t.a+1/2)-(g.θ-z))
    (hp : ∀ p, g.inside p → ¬q.inside p) :
    rate*(2-t.a-g.a) ≤ e+(q.θ-g.θ) ∧ 4*(2-t.a-g.a) ≤ e+(q.θ-g.θ) := by
  have h₀ : Rim.NearEnd g q z :=
    ⟨hg,hf,h.start.toRegular,h.short.2.2.1,
      by constructor <;> linarith only [he,h.free,h.used]⟩
  have ht : 4*(1-q.a-t.a) ≤ e := by
    rcases le_total 0 (q.a+t.a-1) with hz|hz
    · linarith only [h.free,hz,mul_le_mul_of_nonneg_right rate_bounds.2 hz]
    · linarith only [h.due,hz]
  exact ⟨(h.prices hg he hp).1,by linarith only [ht,h₀.strong hp]⟩

end Boost
end
end ElevenPilot.Pressure
