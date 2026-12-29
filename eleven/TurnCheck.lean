module
public import TurnRadial
public import TurnAxisCheck
public import TurnNegative
@[expose] public section

/-!
# End-to-end checker for one transfer entry

For positive turns there are two axis tests (one for each incoming
side), and the radial test. The preceding perturbation proof ensures
that testing these three branches covers every possible square.
-/
namespace ElevenPilot
open Real ElevenOuter
noncomputable section
namespace Turn
set_option maxHeartbeats 1800000
set_option maxRecDepth 2048

private theorem radial_best {t w x a g : ℝ}
    (h : Allowed rr t w x 0 a g) (b : Best rr t w x 0 a g) : 0 ≤ a := by
  have h' : Allowed rr t w x 0 (-a) g := by
    have ht := h.2.2.2.2.2.1
    have he : support x 0 (-a)=support x 0 a := by simp [support]
    exact ⟨h.1,h.2.1,h.2.2.1,by rw [abs_neg]; exact h.2.2.2.1,h.2.2.2.2.1,
      by rw [he]; exact ht,h.2.2.2.2.2.2⟩
  linarith only [b h']

theorem positiveCheck_ok {t w : ℤ} {k : ℕ} (h : positiveCheck t w k = true)
    (ht : |(t:ℝ)| ≤ 11570000000) (hw : |(w:ℝ)| ≤ 11570000000)
    (hp : -scale < t+w) (hk : k ≤ 184320) :
    TurnBound rr ((t:ℝ)/D) ((w:ℝ)/D) (k*turnUnit) := by
  intro x y α γ hxy hn hr ha hg ht' hw'
  have l : Level rr ((t:ℝ)/D) ((w:ℝ)/D) := by
    have h₁ : -(10000000000:ℝ) < (t:ℝ)+w := by exact_mod_cast hp
    unfold D
    exact ⟨by norm_num [rr],by norm_num [rr],by linarith only [(abs_le.mp ht).1],
      by linarith only [(abs_le.mp hw).1],by linarith only [h₁]⟩
  obtain ⟨X,Y,A,G,q,b,hs⟩ := witness l hxy hn hr ha hg ht' hw'
  have hx : 0 ≤ X := (abs_nonneg _).trans q.1
  have hR := wall l q b
  obtain ⟨hA,hG⟩ := tight l q b
  have h₁ := b.nonneg l q
  have h₂ := (q.ranges l).2.2.2.2
  have h₃ := aligned l q b
  have h₄ : Y = 0 ∨ (cos A = 0 ∨ sin A = 0) ∨ (cos G = 0 ∨ sin G = 0) := by
    simpa only [or_assoc] using h₃
  obtain ⟨hc,hsin⟩ := ref_trig hk
  have hu := sub_nonneg.mpr (turnUnit_le hk)
  simp only [positiveCheck,Bool.and_eq_true] at h
  suffices A+G ≤ π-k*turnUnit by linarith only [this,hs]
  rcases h₄ with hY|hA'|hG'
  · subst Y
    rw [neg_zero] at hG
    rw [abs_zero,zero_add,show ((1:ℝ)/2)^2=1/4 by norm_num] at hR
    have hgn : 0 ≤ G := radial_best (by simpa only [neg_zero] using q.flip)
      (by simpa only [neg_zero] using b.flip)
    exact radialCheck_ok h.2 ht hw hc hu hx hR (radial_best q b) hgn h₂.le hA hG
  · obtain ⟨v,hv,hbox,he,hf⟩ := axis_forms hR hx h₁ h₂.le hA' hA hG
    exact axisCheck_ok h.1.1 ht hc hsin hu h₂ hv hbox he hf
  · have hR' : (X+1/2)^2+(|-Y|+1/2)^2=rr^2 := by rwa [abs_neg]
    have h₁' : 0 ≤ G+A := by linarith only [h₁]
    have h₂' : G+A < π := by linarith only [h₂]
    obtain ⟨v,hv,hbox,he,hf⟩ := axis_forms (w:=(t:ℝ)/D) hR' hx h₁' h₂'.le hG' hG (by rw [neg_neg,hA])
    rw [add_comm A G]
    exact axisCheck_ok h.1.2 hw hc hsin hu h₂' hv hbox he hf

end Turn

open Turn

theorem checkTurn_sound {t w lo : ℤ} (h : checkTurn t w lo = true) :
    TurnBound (221386685/10^8) (t/10^8) (w/10^8) (lo*turnUnit) := by
  simp only [checkTurn,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ht,ht'⟩,hw⟩,hw'⟩,h⟩ := h
  have ht₁ : |((t*100:ℤ):ℝ)| ≤ 11570000000 := by
    exact_mod_cast (show |t*100| ≤ 11570000000 by rw [abs_le]; omega)
  have hw₁ : |((w*100:ℤ):ℝ)| ≤ 11570000000 := by
    exact_mod_cast (show |w*100| ≤ 11570000000 by rw [abs_le]; omega)
  rw [show (t:ℝ)/10^8=((t*100:ℤ):ℝ)/D by unfold D; push_cast; ring,
    show (w:ℝ)/10^8=((w*100:ℤ):ℝ)/D by unfold D; push_cast; ring]
  split at h
  · next hp =>
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with hl|⟨hk,h⟩
    · intro x y a g hxy hn _ ha hg h₁ h₂
      have hpos : -(100000000:ℝ) < (t:ℝ)+w := by exact_mod_cast hp
      have h₃ := support_turn hxy hn ha hg h₁ h₂
        (by unfold D; push_cast; linarith only [hpos])
      have h₄ : (lo:ℝ) ≤ 0 := by exact_mod_cast hl
      linarith only [h₃,mul_nonpos_of_nonpos_of_nonneg h₄ turnUnit_pos.le]
    · intro x y a g hxy hn hr ha hg h₁ h₂
      refine le_trans ?_ (positiveCheck_ok h ht₁ hw₁ (by unfold Turn.scale; omega) hk hxy hn hr ha hg h₁ h₂)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show lo ≤ (lo.toNat:ℤ) by omega))
        turnUnit_pos.le
  · next hp =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hl,hk⟩,h⟩ := h
    have he : (lo:ℝ) = -((-lo).toNat:ℝ) := by
      exact_mod_cast (show lo= -((-lo).toNat:ℤ) by omega)
    rw [he]
    intro x y a g hxy hn hr ha hg h₁ h₂
    exact negativeCheck_ok h (by omega) (by omega) (by unfold Turn.scale; omega) hk hxy hn hr ha hg h₁ h₂

end
end ElevenPilot
