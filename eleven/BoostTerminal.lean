module
public import BoostPrice
@[expose] public section

/-! # Crossing the common end square

The weaker rate is useful when the two offsets overlap. For a positive
shortfall the rotation between the end square and its outer neighbour
is constrained to a short interval. This gives a second linear bound. -/
namespace ElevenPilot.Pressure.Boost
open Real Twelve
noncomputable section
set_option maxHeartbeats 2900000
variable {g q : Square} {d : ℝ}

private theorem panel (h : Tight q) (hl : 0 ≤ d) (hu : d ≤ 604/1000)
    (hs : d ≤ 171/100*q.a-522/1000) :
    (q.a+1/2)*(1-cos d) + (q.b-1/2)*sin d ≤ (3/10)*d := by
  have ht := sin_nonneg_of_nonneg_of_le_pi hl (by linarith only [hu,pi_gt_d20])
  have hp := one_sub_sq_div_two_le_cos (x:=d)
  have hx : 0 ≤ q.a+1/2 := by linarith only [h.x]
  have hv : sin d ≤ d := sin_le hl
  have hc : 937/1000*d ≤ sin d := by
    nlinarith only [sin_ge_sub_cube hl,hl,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hu 2) hl]
  have part := mul_le_mul_of_nonneg_left hp hx
  rcases le_total q.a (46/100) with he|he
  · have e : d ≤ 265/1000 := by linarith only [hs,he]
    have v := mul_le_mul_of_nonneg_right he (sq_nonneg d)
    nlinarith only [part,v,hl,hv,mul_le_mul_of_nonneg_right h.Y ht,
      mul_le_mul_of_nonneg_right e hl]
  have k : (q.a+1/2)*d ≤ 2246/1000*q.a-778/1000 := by
    nlinarith only [hs,he,h.X,mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr he)]
  have j : (q.b-1/2)*sin d ≤ (604/1000-q.a)*d := by
    have ha : 0 ≤ 658/1000-q.a := sub_nonneg.mpr h.X
    nlinarith only [hl,hc,mul_le_mul_of_nonneg_left hv ha,mul_le_mul_of_nonneg_right h.upper ht]
  nlinarith only [hl,j,part,mul_le_mul_of_nonneg_right k hl,
    mul_le_mul_of_nonneg_right h.X hl]

private theorem both (h : Tight q) {t : ℝ} (hg : Rim.Seven g t)
    (hl : -(7/100) ≤ d) (hu : d ≤ 604/1000) (hs : d ≤ 171/100*q.a-522/1000) :
    (q.a+1/2)*(1-cos d)+q.b*sin d-|sin d|/2 ≤ 3/10*d ∧
    (g.a-1/2)*(cos d-1)+g.b*sin d-|sin d|/2 ≤ 3/10*d := by
  have hb := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ g.a-1/2 by linarith only [hg.x]) (sub_nonpos.mpr (cos_le_one d))
  rcases le_total 0 d with hd|hd
  · have hn := sin_nonneg_of_nonneg_of_le_pi hd (by linarith only [hu,pi_gt_d20])
    rw [abs_of_nonneg hn]
    constructor
    · linarith only [panel h hd hu hs]
    · nlinarith only [hb,mul_le_mul_of_nonneg_right hg.Y hn,hd,sin_le hd]
  have ha : 0 ≤ -d := by linarith only [hd]
  have he : -d ≤ 7/100 := by linarith only [hl]
  have hh := sin_ge_sub_cube ha
  rw [sin_neg] at hh
  have hn : sin d ≤ 99/100*d := by
    nlinarith only [ha,hh,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha he 2) ha]
  have hn' : sin d ≤ 0 := by linarith only [hn,hd]
  rw [abs_of_nonpos hn']
  constructor
  · have hv : 1-cos d ≤ -(35/1000)*d := by
      nlinarith only [one_sub_sq_div_two_le_cos (x:=d),mul_le_mul_of_nonneg_right he ha]
    nlinarith only [mul_le_mul_of_nonneg_right h.X (sub_nonneg.mpr (cos_le_one d)),
      mul_le_mul_of_nonpos_right h.y hn',hv,hd,hn]
  · nlinarith only [hb,mul_le_mul_of_nonpos_right hg.y hn',hd,hn]

private theorem transverse (h : Tight q) {t : ℝ} (hg : Rim.Seven g t)
    (hl : -(7/100) ≤ d) (hu : d ≤ 604/1000) (hx : d ≤ 83/100*g.b-54/1000) :
    0 ≤ cos d ∧ -7/100 ≤ sin d ∧ sin d ≤ 604/1000 ∧
    |sin d*q.a+cos d*q.b-g.b| < 1 ∧
    |q.b+sin d*g.a-cos d*g.b| < 1 := by
  have hc : 817/1000 ≤ cos d := by
    nlinarith only [one_sub_sq_div_two_le_cos (x:=d),
      mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  have ht : -7/100 ≤ sin d := by
    rcases le_total 0 d with hd|hd
    · linarith only [sin_nonneg_of_nonneg_of_le_pi hd (by linarith only [hu,pi_gt_d20])]
    · have hb := sin_le (neg_nonneg.mpr hd)
      rw [sin_neg] at hb
      linarith only [hb,hl]
  have hs : sin d ≤ 604/1000 ∧ sin d ≤ 83/100*g.b-54/1000 := by
    rcases le_total 0 d with hd|hd
    · exact ⟨(sin_le hd).trans hu,(sin_le hd).trans hx⟩
    have hh : -d ≤ π := by linarith only [hl,pi_gt_d20]
    have hb := sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hd) hh
    rw [sin_neg] at hb
    constructor <;> linarith only [hb,hg.y]
  have hq₁ : 0 ≤ q.a := by linarith only [h.x]
  have hq₂ : 0 ≤ q.b := by linarith only [h.y]
  have hg₁ : 0 ≤ g.a := by linarith only [hg.x]
  have hg₂ : 0 ≤ g.b := by linarith only [hg.y]
  have h₀ : 0 ≤ cos d := by linarith only [hc]
  refine ⟨h₀,ht,hs.1,abs_lt.mpr ⟨?_,?_⟩,abs_lt.mpr ⟨?_,?_⟩⟩
  · linarith only [mul_le_mul_of_nonneg_right ht hq₁,h.X,mul_nonneg h₀ hq₂,hg.Y]
  · linarith only [mul_le_mul_of_nonneg_right hs.1 hq₁,h.X,
      mul_le_mul_of_nonneg_right (cos_le_one d) hq₂,h.Y,hg.y]
  · linarith only [mul_le_mul_of_nonneg_right ht hg₁,hg.X,
      mul_le_mul_of_nonneg_right (cos_le_one d) hg₂,hg.Y,h.y]
  · linarith only [mul_le_mul_of_nonneg_right hc hg₂,h.Y,hg.Y,hg.X,
      mul_le_mul_of_nonneg_left hs.2 (show (0:ℝ) ≤ 163/100 by norm_num),
      mul_le_mul_of_nonneg_right hs.2 hg₁,
      mul_le_mul_of_nonneg_left hg.X (show 0 ≤ 83/100*g.b-54/1000 by linarith only [hg.y])]

theorem terminal (h : Tight q) {t : ℝ} (hg : Rim.Seven g t)
    (hp : ∀ p, g.inside p → ¬q.inside p)
    (hl : -(7/100) ≤ q.θ-g.θ) (hu : q.θ-g.θ ≤ 604/1000)
    (hs : q.θ-g.θ ≤ 171/100*q.a-522/1000)
    (hx : q.θ-g.θ ≤ 83/100*g.b-54/1000) :
    10/3*(1+q.a-g.a) ≤ q.θ-g.θ := by
  obtain ⟨ha,hb⟩ := both h hg hl hu hs
  obtain ⟨hc,hd,he,hf,hh⟩ := transverse h hg hl hu hx
  have h₀ := tax_min (q.θ-g.θ)
  rw [abs_of_nonneg hc] at h₀
  have hr := Three.sat hp
  dsimp only at hr
  rw [abs_of_nonneg hc] at hr
  rcases hr with h₁|h₂|h₃|h₄
  · rcases le_abs.mp h₁ with h₁|h₁
    · linarith only [h₁,h₀,h.X,h.Y,hg.x,
        mul_le_mul_of_nonneg_right (cos_le_one (q.θ-g.θ)) (show 0 ≤ q.a by linarith only [h.x]),
        mul_le_mul_of_nonneg_right hd (show 0 ≤ q.b by linarith only [h.y])]
    · linarith only [h₁,ha]
  · linarith only [h₂,hf,h₀]
  · rcases le_abs.mp h₃ with h₃|h₃
    · linarith only [h₃,h₀,h.X,hg.Y,mul_nonneg hc (show 0 ≤ g.a by linarith only [hg.x]),
        mul_le_mul_of_nonneg_right hd (show 0 ≤ g.b by linarith only [hg.y])]
    · linarith only [hb,h₃]
  · linarith only [h₄,hh,h₀]

end
end ElevenPilot.Pressure.Boost
