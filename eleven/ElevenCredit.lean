module
public import ElevenLipschitz
@[expose] public section

/-!
# Correcting the loss at a height-bin boundary

Loosening the two half-plane constraints independently permits each
inward normal to rotate through at least the transformed height
difference. Therefore a turn bound at the two lower endpoints extends
with a sum of two phase increments. At an intermediate separator the
opposite increments combine, even though the precise height is unknown.
-/
namespace ElevenPilot
open Real ElevenOuter
noncomputable section
set_option maxHeartbeats 1300000

theorem phase_le {R t u : ℝ} (hr : 0 < R) (h : t ≤ u) : phase R t ≤ phase R u :=
  arcsin_le_arcsin (div_le_div_of_nonneg_right (add_le_add_left h _) hr.le)

theorem phase_support_abs {R x y : ℝ} (hr : 2213/1000 ≤ R) (hr' : R ≤ 1107/500)
    (hxy : |y| ≤ x) (hn : 1 ≤ x^2+y^2) (hw : (x+1/2)^2+(|y|+1/2)^2 ≤ R^2)
    (a : ℝ) : |support x y a+1| < R := by
  obtain ⟨d,hd,hx,hy,he⟩ := radial_center hxy hn
  have h₀ : 0 ≤ x := (abs_nonneg y).trans hxy
  have h : d ≤ x+|y| := by
    nlinarith only [hd,he,sq_abs y,mul_nonneg h₀ (abs_nonneg y),h₀,abs_nonneg y]
  have h₁ : d ≤ 1657/1000 := by
    nlinarith only [hd,h,he,hw,sq_abs y,hr,hr']
  have h₂ := support_cos a hx hy
  have h₃ := mul_le_of_le_one_right (show 0 ≤ d by linarith only [hd]) (cos_le_one (a-beta x y))
  have h₄ := mul_le_mul_of_nonneg_left (neg_one_le_cos (a-beta x y)) (show 0 ≤ d by linarith only [hd])
  have h₅ : d*cos (a-beta x y)=x*cos a+y*sin a := by
    rw [cos_sub]
    linear_combination cos a * hx + sin a * hy
  refine abs_lt.mpr ⟨?_,by linarith only [h₁,h₂,h₃,hr]⟩
  rw [support]
  linarith only [h₁,h₄,h₅,hr,abs_cos_le_one a,abs_sin_le_one a]

private theorem gain {R x y a t h : ℝ} (hr : 2213/1000 ≤ R) (hr' : R ≤ 1107/500)
    (hxy : |y| ≤ x) (hn : 1 ≤ x^2+y^2) (hw : (x+1/2)^2+(|y|+1/2)^2 ≤ R^2)
    (ha : |a-beta x y| ≤ π) (ht : -1157/1000 ≤ t) (hl : t ≤ h) (hh : h ≤ support x y a) :
    |a+(phase R h-phase R t)-beta x y| ≤ π ∧
      t ≤ support x y (a+(phase R h-phase R t)) := by
  have hp : 0 < R := by linarith only [hr]
  have h₀ : 0 ≤ x := (abs_nonneg y).trans hxy
  have hm := phase_support_abs hr hr' hxy hn hw
  have step (b : ℝ) (hb : a ≤ b) (hu : b ≤ a+(phase R h-phase R t)) :
      t ≤ support x y b := by
    have h₁ := (abs_le.mp (phase_lipschitz hp (x:=x) (y:=y)
      (by rwa [abs_of_nonneg h₀]) hm hb)).1
    have h₂ : phase R t ≤ phase R (support x y b) := by
      linarith only [h₁,hu,phase_le hp hh]
    by_contra! hx
    have he : -1 ≤ (support x y b+1)/R := by
      rw [le_div_iff₀ hp]; linarith only [(abs_lt.mp (hm b)).1]
    have hy : (t+1)/R ≤ 1 := by rw [div_le_one hp]; linarith only [hl,hh,(abs_lt.mp (hm a)).2]
    exact not_lt.mpr h₂ (arcsin_lt_arcsin he (div_lt_div_of_pos_right (by linarith only [hx]) hp) hy)
  have hpos := phase_le hp hl
  refine ⟨abs_le.mpr ⟨by linarith only [hpos,(abs_le.mp ha).1],?_⟩,
    step _ (by linarith only [hpos]) le_rfl⟩
  by_contra! he
  have h₁ := step (beta x y+π) (by linarith only [(abs_le.mp ha).2]) (by linarith only [he])
  obtain ⟨d,hd,hx,hy,_⟩ := radial_center hxy hn
  have h₂ := support_cos (beta x y+π) hx hy
  rw [add_sub_cancel_left,cos_pi] at h₂
  linarith only [h₁,h₂,hd,ht]

theorem TurnBound.raise {R t w lo t' w' : ℝ} (h : TurnBound R t w lo)
    (hr : 2213/1000 ≤ R) (hr' : R ≤ 1107/500)
    (ht : -1157/1000 ≤ t) (hw : -1157/1000 ≤ w) (ht' : t ≤ t') (hw' : w ≤ w') :
    TurnBound R t' w' (lo+(phase R t'-phase R t)+(phase R w'-phase R w)) := by
  intro x y a g hxy hn hf ha hg h₁ h₂
  obtain ⟨xa,ya⟩ := gain hr hr' hxy hn hf ha ht ht' h₁
  obtain ⟨xg,yg⟩ := gain (x:=x) (y:=-y) (a:=g) hr hr'
    (by rwa [abs_neg]) (by rwa [neg_sq]) (by rwa [abs_neg])
    (by rwa [beta_neg,sub_neg_eq_add]) hw hw' h₂
  rw [beta_neg,sub_neg_eq_add] at xg
  linarith only [h hxy hn hf xa xg ya yg]

private theorem phase_d {R t : ℝ} (hr : 2213/1000 ≤ R) (ht : |t| ≤ 1157/1000) :
    HasDerivAt (phase R) (1/√(1-((t+1)/R)^2)*(1/R)) t := by
  have hp : 0 < R := by linarith only [hr]
  have h₁ : -1 < (t+1)/R := by rw [lt_div_iff₀ hp]; linarith only [(abs_le.mp ht).1,hr]
  have h₂ : (t+1)/R < 1 := by rw [div_lt_one hp]; linarith only [(abs_le.mp ht).2,hr]
  exact (hasDerivAt_arcsin h₁.ne' h₂.ne).comp t (((hasDerivAt_id' t).add_const 1).div_const R)

def jointPhase (R t : ℝ) := phase R t+phase R (-t)

theorem jointPhase_mono {R : ℝ} (hr : 2213/1000 ≤ R) :
    MonotoneOn (jointPhase R) (Set.Icc 0 (1157/1000)) := by
  have step (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) (1157/1000)) :
      ∃ d : ℝ, HasDerivAt (jointPhase R) d t ∧ 0 ≤ d := by
    have hp : 0 < R := by linarith only [hr]
    have h : |t| ≤ 1157/1000 := by rw [abs_of_nonneg ht.1]; exact ht.2
    have h₁ := phase_d hr h
    have h₂ := (phase_d hr (show |-t| ≤ 1157/1000 by rwa [abs_neg])).comp t ((hasDerivAt_id' t).neg)
    refine ⟨_,h₁.add h₂,?_⟩
    have hh : 0 < 1-((t+1)/R)^2 := by
      rw [div_pow,sub_pos,div_lt_one (by positivity)]
      nlinarith only [hr,ht.1,ht.2]
    have hle : 1-((t+1)/R)^2 ≤ 1-((-t+1)/R)^2 := by
      rw [div_pow,div_pow]
      exact sub_le_sub_left (div_le_div_of_nonneg_right (by linarith only [ht.1]) (sq_nonneg R)) _
    have hs := one_div_le_one_div_of_le (sqrt_pos_of_pos hh) (sqrt_le_sqrt hle)
    linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ 1/R by positivity)]
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
  · intro t ht
    obtain ⟨_,hd,_⟩ := step _ ht
    exact hd.continuousAt.continuousWithinAt
  · intro t ht
    obtain ⟨_,hd,_⟩ := step _ (interior_subset ht)
    exact hd.differentiableAt.differentiableWithinAt
  · intro t ht
    obtain ⟨_,hd,hp⟩ := step _ (interior_subset ht)
    rwa [hd.deriv]

theorem jointPhase_min {R t w h : ℝ} (hr : 2213/1000 ≤ R) (hh : |h| ≤ 1157/1000)
    (ht : t ≤ h) (hw : w ≤ -h) :
    jointPhase R (max 0 (max t w)) ≤ jointPhase R h := by
  have he : max 0 (max t w) ≤ |h| := max_le (abs_nonneg _)
    (max_le (ht.trans (le_abs_self _)) (hw.trans (neg_le_abs _)))
  have ha : jointPhase R |h|=jointPhase R h := by
    rcases le_total 0 h with hx|hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx,jointPhase,jointPhase,neg_neg,add_comm]
  rw [←ha]
  exact jointPhase_mono hr ⟨le_max_left _ _,he.trans hh⟩ ⟨abs_nonneg _,hh⟩ he

end
end ElevenPilot
