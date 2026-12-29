module
public import BadgeClock
@[expose] public section

/-! ## Separating the two ends of the four-square band -/
namespace ElevenPilot.Badge
open Real Twelve Pressure
noncomputable section
set_option maxHeartbeats 2000000

variable {X Y C D g : ℝ} {q t u : Square} {b c : Bool}

private theorem projected (hx : 45/100 ≤ X) (hX : X ≤ 522/1000)
    (hy : 0 ≤ Y) (hY : Y ≤ 3/10)
    (hc : 3/10 ≤ C) (hC : C ≤ 658/1000) (hd : 3/10 ≤ D) (hD : D ≤ 658/1000)
    (hs : C+D ≤ 11/10) (hg : |g| ≤ π/6) :
    0 ≤ cos g ∧
    -(1+cos g+|sin g|)/2 < X+D*cos g-C*sin g ∧
    -(1+cos g+|sin g|)/2 < D+X*cos g+Y*sin g ∧
    |Y+D*sin g+C*cos g| < (1+cos g+|sin g|)/2 ∧
    |C-X*sin g+Y*cos g| < (1+cos g+|sin g|)/2 := by
  have h₁ : |sin g| ≤ 53/100 := by
    linarith only [hg,pi_lt_d20,show |sin g| ≤ |g| from abs_sin_le_abs]
  have h₂ : 85/100 ≤ cos g := by
    have a := pow_le_pow_left₀ (abs_nonneg g)
      (show |g| ≤ 53/100 by linarith only [hg,pi_lt_d20]) 2
    rw [sq_abs] at a
    linarith only [a,one_sub_sq_div_two_le_cos (x:=g)]
  have hn : 0 ≤ cos g := by linarith only [h₂]
  have ht : 1 ≤ cos g+|sin g| := by
    have h := tax_min g
    rwa [abs_of_nonneg hn] at h
  have h₃ : |D*sin g| ≤ D*|sin g| := by rw [abs_mul,abs_of_nonneg
    (show 0 ≤ D by linarith only [hd])]
  have h₄ : |C*sin g| ≤ 658/1000*|sin g| := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ C by linarith only [hc])]
    exact mul_le_mul_of_nonneg_right hC (abs_nonneg _)
  have h₅ : |Y*sin g| ≤ 3/10*|sin g| := by
    rw [abs_mul,abs_of_nonneg hy]
    exact mul_le_mul_of_nonneg_right hY (abs_nonneg _)
  have h₆ : |X*sin g| ≤ 522/1000*|sin g| := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ X by linarith only [hx])]
    exact mul_le_mul_of_nonneg_right hX (abs_nonneg _)
  refine ⟨hn,?_,?_,abs_lt.mpr ⟨?_,?_⟩,abs_lt.mpr ⟨?_,?_⟩⟩
  · linarith only [hx,ht,h₁,(abs_le.mp h₄).2,mul_le_mul_of_nonneg_right hd hn,h₂]
  · linarith only [hd,ht,h₁,(abs_le.mp h₅).1,mul_le_mul_of_nonneg_right hx hn,h₂]
  · linarith only [ht,h₁,hy,(abs_le.mp h₃).1,mul_le_mul_of_nonneg_right hD (abs_nonneg (sin g)),
      mul_le_mul_of_nonneg_right hc hn,h₂]
  · linarith only [hY,(abs_le.mp h₃).2,cos_le_one g,abs_nonneg (sin g),
      mul_le_mul_of_nonneg_right hC (show 0 ≤ cos g-|sin g| by linarith only [h₁,h₂]),
      mul_le_mul_of_nonneg_right hs (abs_nonneg (sin g))]
  · linarith only [hc,(abs_le.mp h₆).2,mul_nonneg hy hn,h₂,h₁]
  · linarith only [hC,(abs_le.mp h₆).1,mul_le_mul_of_nonneg_right hY hn,h₂,h₁]

private theorem coefficients (hx : 45/100 ≤ X) (hy : 0 ≤ Y) (hY : Y ≤ 3/10)
    (hc : 3/10 ≤ C) (hC : C ≤ 658/1000) (hd : 3/10 ≤ D)
    (hg : |g| ≤ π/6)
    (h : (1+cos g+|sin g|)/2 ≤ X+D*cos g-C*sin g ∨
       (1+cos g+|sin g|)/2 ≤ D+X*cos g+Y*sin g) :
    (0 ≤ g → g-rate*(D+X-1) ≤ 70/100*g) ∧
    (g ≤ 0 ∨ Y ≤ 18/100 → g-rate*(D+X-1) ≤ 51/100*g) := by
  have h₀ : |g| ≤ 53/100 := by linarith only [hg,pi_lt_d20]
  have h₁ : 1-cos g ≤ 53/200*|g| := by
    have a := mul_le_mul_of_nonneg_right h₀ (abs_nonneg g)
    rw [←pow_two,sq_abs] at a
    linarith only [a,one_sub_sq_div_two_le_cos (x:=g)]
  have hn := sub_nonneg.mpr (cos_le_one g)
  rcases le_total 0 g with hp|hp
  · rw [abs_of_nonneg hp] at h₀ h₁
    have hs := sin_nonneg_of_nonneg_of_le_pi hp (by linarith only [h₀,pi_gt_d20])
    have hs₁ : 95/100*g ≤ sin g := by
      linarith only [sin_ge_sub_cube hp,hp,mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hp h₀ 2) hp]
    rw [abs_of_nonneg hs] at h
    have h₂ : 176/1000*g ≤ D+X-1 := by
      rcases h with h|h
      · linarith only [h,hp,h₁,hs₁,mul_le_mul_of_nonneg_right hd hn,mul_le_mul_of_nonneg_right hc hs]
      · linarith only [h,hp,h₁,hs₁,mul_le_mul_of_nonneg_right hx hn,mul_le_mul_of_nonneg_right hY hs]
    have h₃ : g-rate*(D+X-1) ≤ 70/100*g := by
      linarith only [hp,mul_le_mul_of_nonneg_right rate_bounds.1 hp,
        mul_le_mul_of_nonneg_left h₂ rate_pos.le]
    refine ⟨fun _ => h₃,?_⟩
    rintro (v|v)
    · linarith only [h₃,v]
    have h₄ : 29/100*g ≤ D+X-1 := by
      rcases h with h|h
      · linarith only [h,hp,h₁,hs₁,mul_le_mul_of_nonneg_right hd hn,mul_le_mul_of_nonneg_right hc hs]
      · linarith only [h,hp,h₁,hs₁,mul_le_mul_of_nonneg_right hx hn,mul_le_mul_of_nonneg_right v hs]
    linarith only [hp,mul_le_mul_of_nonneg_right rate_bounds.1 hp,
      mul_le_mul_of_nonneg_left h₄ rate_pos.le]
  · rw [abs_of_nonpos hp] at h₁
    have hs : |sin g| ≤ -g := by
      rw [←abs_of_nonpos hp];exact abs_sin_le_abs
    have h₂ : 22/100*g ≤ D+X-1 := by
      rcases h with h|h
      · linarith only [h,hp,h₁,hs,mul_le_mul_of_nonneg_right hd hn,
          mul_le_mul_of_nonneg_right hC (abs_nonneg (sin g)),
          mul_le_mul_of_nonneg_left (neg_le_abs (sin g)) (show 0 ≤ C by linarith only [hc])]
      · linarith only [h,hp,h₁,abs_nonneg (sin g),mul_le_mul_of_nonneg_right hx hn,
          mul_le_mul_of_nonneg_right hY (abs_nonneg (sin g)),
          mul_le_mul_of_nonneg_left (le_abs_self (sin g)) hy]
    have hh : g-rate*(D+X-1) ≤ 51/100*g := by
      linarith only [hp,mul_le_mul_of_nonpos_right rate_bounds.2 hp,
        mul_le_mul_of_nonneg_left h₂ rate_pos.le]
    exact ⟨fun v => by linarith only [hh,v],fun _ => hh⟩

theorem Ridge.opposite (h : Ridge q t u b c) (hx : q.a ≤ 522/1000) (hy : 6/100 < q.b) :
    let g := u.θ-q.θ+axis c-3*π/2
    let D := (face u (!c)).a
    (0 ≤ g → g-rate*(D+q.a-1) ≤ 70/100*g) ∧
    (g ≤ 0 ∨ q.b ≤ 18/100 → g-rate*(D+q.a-1) ≤ 51/100*g) := by
  obtain ⟨hu,hd,hg⟩ := h.cross (by linarith only [hx]) hy
  have hs := hu.upper
  rw [reverse_across,add_comm] at hs
  have hs' : 0 ≤ q.b := by linarith only [hy]
  have pp := projected h.x hx hs' h.Y h.third_low h.third.X hd hu.X hs hg
  obtain ⟨hc,p,r,s,w⟩ := pp
  apply coefficients h.x hs' h.Y h.third_low h.third.X hd hg
  let v := face u (!c)
  let g := u.θ-q.θ+axis c-3*π/2
  have sep : ∀ z, q.inside z → ¬v.inside z := fun z h₁ h₂ =>
    h.qu z h₁ ((face_inside u (!c) z).mp h₂)
  have ht := Three.sat sep
  dsimp only at ht
  have he : v.θ-q.θ=g+π := by
    unfold v g
    rw [face_angle]
    linarith only [axis_flip c]
  rw [he,cos_add_pi,sin_add_pi,abs_neg,abs_neg,abs_of_nonneg hc] at ht
  unfold v g at ht
  rw [reverse_across] at ht
  rcases ht with a|a|a|a
  · left;rcases le_abs.mp a with a|a <;> linarith only [a,p]
  · rcases le_abs.mp a with a|a <;> linarith only [a,abs_lt.mp s]
  · right;rcases le_abs.mp a with a|a <;> linarith only [a,r]
  · rcases le_abs.mp a with a|a <;> linarith only [a,abs_lt.mp w]

end
end ElevenPilot.Badge
