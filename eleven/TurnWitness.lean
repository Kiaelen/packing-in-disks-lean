module
public import TurnAligned
@[expose] public section

namespace ElevenPilot
open Real ElevenOuter Turn
noncomputable section
set_option maxHeartbeats 1000000

theorem Turn.witness {R t w x y α γ : ℝ} (l : Level R t w)
    (hxy : |y| ≤ x) (hn : 1 ≤ x^2+y^2) (hr : (x+1/2)^2+(|y|+1/2)^2 ≤ R^2)
    (ha : |α-beta x y| ≤ π) (hg : |γ+beta x y| ≤ π)
    (ht : t ≤ support x y α) (hw : w ≤ support x (-y) γ) :
    ∃ X Y A G, Allowed R t w X Y A G ∧ Best R t w X Y A G ∧ α+γ ≤ A+G := by
  have h₁ := (side_range hxy hn l.tl ht (.inr ha)).2
  have h₂ := (side_range (y:=-y) (by rwa [abs_neg]) (by rwa [neg_sq]) l.wl hw
    (.inr (by rwa [beta_neg,sub_neg_eq_add]))).2
  exact maximum l ⟨hxy,hn,hr,h₁.le,h₂.le,ht,hw⟩

private theorem axis_coord {x y a : ℝ} (hx : 7/10 ≤ x)
    (ht : -1157/1000 ≤ support x y a) (ha : cos a = 0 ∨ sin a = 0) :
    x-1/2=support x y a ∨ |y|=|support x y a+1/2| := by
  have h := sin_sq_add_cos_sq a
  rcases ha with c|s
  · have hu : |sin a| = 1 := by nlinarith [sq_abs (sin a),abs_nonneg (sin a)]
    right
    simp only [support,c,abs_zero,zero_add,mul_zero,hu,sub_add_cancel,abs_mul,mul_one]
  · have hu : |cos a| = 1 := by nlinarith [sq_abs (cos a),abs_nonneg (cos a)]
    left
    simp only [support,s,abs_zero,add_zero,mul_zero,hu] at ht ⊢
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp (show cos a^2 = (1:ℝ)^2 by nlinarith only [h,s])) with h'|h'
    · rw [h',mul_one]
    · rw [h'] at ht; linarith only [ht,hx]

/-- If the two inward heights sum to more than −1, some turn no larger
than the original one occurs at one of finitely many wall centers. -/
theorem positive_turn {R t w x y α γ : ℝ}
    (rl : 2213/1000 ≤ R) (rh : R ≤ 1107/500)
    (tl : -1157/1000 ≤ t) (wl : -1157/1000 ≤ w) (pos : -1 < t+w)
    (hxy : |y| ≤ x) (hn : 1 ≤ x^2+y^2) (hr : (x+1/2)^2+(|y|+1/2)^2 ≤ R^2)
    (ha : |α-beta x y| ≤ π) (hg : |γ+beta x y| ≤ π)
    (ht : t ≤ support x y α) (hw : w ≤ support x (-y) γ) :
    ∃ X Y A G, (X+1/2)^2+(|Y|+1/2)^2 = R^2 ∧ |Y| ≤ X ∧ 1 ≤ X^2+Y^2 ∧
      |A| ≤ π ∧ |G| ≤ π ∧ support X Y A=t ∧ support X (-Y) G=w ∧ α+γ≤A+G ∧
      (Y=0 ∨ X=|Y| ∨ X-1/2=t ∨ X-1/2=w ∨ |Y|=|t+1/2| ∨ |Y|=|w+1/2|) := by
  have l : Level R t w := ⟨rl,rh,tl,wl,pos⟩
  obtain ⟨X,Y,A,G,h,b,hs⟩ := Turn.witness l hxy hn hr ha hg ht hw
  obtain ⟨h₁,h₂⟩ := tight l h b
  refine ⟨X,Y,A,G,wall l h b,h.1,h.2.1,h.2.2.2.1,h.2.2.2.2.1,h₁,h₂,hs,?_⟩
  have hx := x_min h.1 h.2.1
  have hw' : -1157/1000 ≤ support X (-Y) G := by rw [h₂]; exact wl
  have ht' : -1157/1000 ≤ support X Y A := by rw [h₁]; exact tl
  have hc : Y = 0 ∨ (cos A = 0 ∨ sin A = 0) ∨ (cos G = 0 ∨ sin G = 0) := by
    simpa only [or_assoc] using aligned l h b
  rcases hc with hy|ha'|hg'
  · exact .inl hy
  · have d := axis_coord hx ht' ha'
    rw [h₁] at d
    tauto
  · have d := axis_coord hx hw' hg'
    rw [h₂,abs_neg] at d
    tauto

end
end ElevenPilot
