module
public import TurnBase
@[expose] public section

/-!
# A common perturbation of the wall and the two lines

Use the farthest corner (p,q), with p ≥ q ≥ 1/2. Rotate both normals
by ε, and the farthest corner by ε−arcsin(k sin ε). The coefficient
of sin ε in the change of the support value is the following slope.
We choose k between 0 and 2/3 so that, for one sign of ε, both
linear terms help. This permits a proof by exact inequalities.
-/
namespace ElevenPilot.Turn
open Real
noncomputable section
set_option maxHeartbeats 1400000

def drift (a : ℝ) : ℝ :=
  (if 0 < cos a then sin a else 0) - (if 0 < sin a then cos a else 0)

def slope (p q k a : ℝ) : ℝ := drift a - k*(p*sin a-q*cos a)

private theorem obtuse {p q c s : ℝ} (hp : 39/25 ≤ p) (hq : 1/2 ≤ q)
    (hc : c < 0) (hs : 0 < s) (hu : s^2+c^2=1)
    (ht : -1157/1000 ≤ p*c+(q-1)*s) :
    3/2*(-c) ≤ p*s-q*c := by
  by_contra! h
  have hq' : q < 3/2 := by
    by_contra! h'
    linarith only [h,mul_le_mul_of_nonpos_right h' hc.le,
      mul_pos (show 0 < p by linarith) hs]
  have hc' : -1 ≤ c := by nlinarith only [hu,sq_nonneg s]
  have ub : 39/25*s < 3/2-q := by
    linarith only [h,mul_le_mul_of_nonneg_right hp hs.le,
      mul_le_mul_of_nonneg_left hc' (sub_nonneg.mpr hq'.le)]
  rcases le_total q 1 with hz|hz
  · have hl : s < 13/20 := by linarith only [ub,hq]
    have hb : c ≤ -3/4 := by nlinarith only [hu,hl,hc,hs]
    linarith only [ht,mul_le_mul_of_nonpos_right hp hc.le,hb,
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) hs.le]
  · have hl : s < 1/3 := by linarith only [ub,hz]
    have hb : c ≤ -9/10 := by nlinarith only [hu,hl,hc,hs]
    linarith only [ht,mul_le_mul_of_nonpos_right hp hc.le,hb,hl,
      mul_le_mul_of_nonneg_right hq'.le hs.le]

private theorem slope_k {a p q : ℝ} (hp : 39/25 ≤ p)
    (hq : 1/2 ≤ q) (hqp : q ≤ p) (hs : 0 < sin a)
    (hca : cos a ≤ sin a) (ht : -1157/1000 ≤ support (p-1/2) (q-1/2) a) :
    ∃ k : ℝ, 0 ≤ k ∧ k ≤ 2/3 ∧ slope p q k a = 0 := by
  rcases hca.eq_or_lt with he|hca
  · exact ⟨0,le_rfl,by norm_num,by simp [slope,drift,he,hs]⟩
  have hd : 0 < p*sin a-q*cos a := by
    linarith only [mul_le_mul_of_nonneg_right hqp hs.le,
      mul_lt_mul_of_pos_left hca (show 0 < q by linarith)]
  have h₁ : 0 ≤ drift a := by
    unfold drift
    rw [ite_eq_left hs]
    split <;> linarith
  have h₂ : 3/2 * drift a ≤ p*sin a-q*cos a := by
    unfold drift
    rw [ite_eq_left hs]
    rcases lt_or_ge 0 (cos a) with h|h
    · rw [ite_eq_left h]
      linarith only [mul_le_mul_of_nonneg_right hqp h.le,
        mul_nonneg (sub_nonneg.mpr (show 3/2 ≤ p by linarith)) (sub_nonneg.mpr hca.le)]
    · rw [ite_eq_right (not_lt.mpr h),zero_sub]
      rcases h.eq_or_lt with h|h
      · linarith only [hd,h]
      · apply obtuse hp hq h hs (sin_sq_add_cos_sq a)
        unfold support at ht
        rw [abs_of_neg h,abs_of_pos hs] at ht
        linarith only [ht]
  refine ⟨drift a/(p*sin a-q*cos a),div_nonneg h₁ hd.le,?_,?_⟩
  · rw [div_le_iff₀ hd]; linarith only [h₂]
  · unfold slope
    rw [div_mul_cancel₀ _ hd.ne',sub_self]

private theorem neg_slope_k {a p q : ℝ} (hp : 39/25 ≤ p)
    (hq : 1/2 ≤ q) (hs : sin a < 0) :
    ∃ k : ℝ, 0 ≤ k ∧ k ≤ 2/3 ∧ slope p q k a = 0 := by
  rcases lt_or_ge 0 (cos a) with h|h
  · have hd : 0 < q*cos a-p*sin a := by
      exact sub_pos.mpr ((mul_neg_of_pos_of_neg (by linarith) hs).trans
        (mul_pos (by linarith) h))
    refine ⟨-sin a/(q*cos a-p*sin a),div_nonneg (by linarith) hd.le,?_,?_⟩
    · rw [div_le_iff₀ hd]
      linarith only [mul_le_mul_of_nonpos_right hp hs.le,hs,
        mul_pos (show 0 < q by linarith) h]
    · unfold slope drift
      rw [ite_eq_left h,ite_eq_right (not_lt.mpr hs.le)]
      have z := div_mul_cancel₀ (-sin a) hd.ne'
      linarith only [z]
  · exact ⟨0,le_rfl,by norm_num,by simp [slope,drift,not_lt.mpr h,not_lt.mpr hs.le]⟩

theorem common_slope {p q a b : ℝ} (hp : 39/25 ≤ p) (hq : 1/2 ≤ q)
    (hqp : q ≤ p) (ha : |a| < π) (hb : |b| < π) (hab : b ≤ a)
    (ht : -1157/1000 ≤ support (p-1/2) (q-1/2) a) (hsb : sin b ≠ 0) :
    ∃ k : ℝ, 0 ≤ k ∧ k ≤ 2/3 ∧
      ((0 ≤ slope p q k a ∧ 0 ≤ slope p q k b) ∨
       (slope p q k a ≤ 0 ∧ slope p q k b ≤ 0)) := by
  have choose (k : ℝ) (h : slope p q k a = 0 ∨ slope p q k b = 0) :
      (0 ≤ slope p q k a ∧ 0 ≤ slope p q k b) ∨
      (slope p q k a ≤ 0 ∧ slope p q k b ≤ 0) := by
    rcases h with h|h <;> rw [h] <;> simp [le_total]
  rcases lt_or_ge b 0 with h|h
  · obtain ⟨k,hk,hk',hz⟩ := neg_slope_k hp hq (sin_neg_of_neg_of_neg_pi_lt h (abs_lt.mp hb).1)
    exact ⟨k,hk,hk',choose k (.inr hz)⟩
  have hb' : 0 < b := lt_of_le_of_ne h (fun e => hsb (by rw [← e,sin_zero]))
  have ha' := hb'.trans_le hab
  have hs := sin_pos_of_pos_of_lt_pi ha' (abs_lt.mp ha).2
  rcases le_or_gt (cos a) (sin a) with hu|hu
  · obtain ⟨k,hk,hk',hz⟩ := slope_k hp hq hqp hs hu ht
    exact ⟨k,hk,hk',choose k (.inl hz)⟩
  · have hv := sin_pos_of_pos_of_lt_pi hb' (abs_lt.mp hb).2
    have hc := cos_le_cos_of_nonneg_of_le_pi h (abs_lt.mp ha).2.le hab
    have hs' : sin b ≤ cos b := by
      nlinarith only [hs,hv,hu,hc,sin_sq_add_cos_sq a,sin_sq_add_cos_sq b]
    have hca := hs.trans hu
    have hcb := hv.trans_le hs'
    exact ⟨0,le_rfl,by norm_num,.inr ⟨by simp [slope,drift,hca,hs,hu.le],
      by simp [slope,drift,hcb,hv,hs']⟩⟩

end
end ElevenPilot.Turn
