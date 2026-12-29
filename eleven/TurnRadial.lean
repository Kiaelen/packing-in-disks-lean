module
public import TurnRadialRaw
@[expose] public section
namespace ElevenPilot.Turn
open Real
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 2048

private theorem radial_coordinates {t : ℤ} {x c s : ℝ}
    (ht : |(t:ℝ)| ≤ 11570000000) (hx : 0 ≤ x)
    (hr : (x+1/2)^2+1/4 = rr^2)
    (hs : 0 ≤ s) (hu : s^2+c^2=1)
    (he : x*c-(|c|+s)/2=(t:ℝ)/D) :
    let a := root (rad*rad-half*half) - (if -half ≤ t then scale else 0)
    (10000000000:ℝ) ≤ a ∧ (a:ℝ) ≤ 22000000000 ∧
      |(a:ℝ)*c-H*s-t| ≤ 1 ∧ 4000000000 ≤ (a:ℝ)*s+H*c := by
  let n := root (rad*rad-half*half)
  have hz : ((rad*rad-half*half:ℤ):ℝ)=(D*(x+1/2))^2 := by
    unfold rad half D rr at *
    push_cast
    linarith only [hr]
  have hfit : (n:ℝ) ≤ D*(x+1/2) ∧ D*(x+1/2) < (n:ℝ)+1 :=
    root_fit (by unfold D; positivity) hz
  have hn : (21000000000:ℝ) ≤ n ∧ (n:ℝ) ≤ 22000000000 := by
    have h : (211:ℝ)/100 < x+1/2 ∧ x+1/2 < 22/10 := by
      unfold rr at *
      constructor <;> nlinarith only [hr,hx]
    unfold D at *
    constructor <;> linarith only [hfit,h]
  have hsum : 1 ≤ |c|+s := by
    nlinarith only [hu,sq_abs c,abs_nonneg c,hs,mul_nonneg (abs_nonneg c) hs]
  have herror : |((n:ℝ)-D*(x+1/2))*c| ≤ 1 := by
    have h₁ : |(n:ℝ)-D*(x+1/2)| ≤ 1 := abs_le.mpr
      ⟨by linarith only [hfit],by linarith only [hfit]⟩
    have h₂ : |c| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith only [hu,sq_nonneg s]
    simpa only [one_mul] using mul_bound h₁ h₂
  intro a
  rcases le_or_gt 0 c with hc|hc
  · rw [abs_of_nonneg hc] at he hsum
    have h₁ : -half ≤ t := by
      have h₂ : -(5000000000:ℝ) ≤ t := by
        have h₃ : 1/2 ≤ x := by unfold rr at *; nlinarith only [hr,hx]
        have h₄ : s ≤ 1 := by nlinarith only [hu,sq_nonneg c]
        unfold D at *
        linarith only [he,mul_nonneg (sub_nonneg.mpr h₃) hc,h₄]
      exact_mod_cast h₂
    have ha : (a:ℝ)=(n:ℝ)-D := by
      unfold a
      rw [ite_eq_left h₁,Int.cast_sub]
      unfold scale D n
      push_cast
      rfl
    rw [ha]
    have h₃ := mul_le_mul_of_nonneg_right hn.1 hs
    unfold H D at *
    rw [abs_le] at herror ⊢
    exact ⟨by linarith only [hn],by linarith only [hn],
      ⟨by linarith only [he,herror],by linarith only [he,herror]⟩,
      by linarith only [h₃,hs,hsum]⟩
  · rw [abs_of_neg hc] at he hsum
    have h₁ : t < -half := by
      have h₂ : (t:ℝ) < -5000000000 := by
        have h₃ : 0 < x := by unfold rr at *; nlinarith only [hr,hx]
        unfold D at *
        linarith only [he,mul_neg_of_pos_of_neg h₃ hc,hsum]
      exact_mod_cast h₂
    have ha : (a:ℝ)=n := by unfold a n; rw [ite_eq_right h₁.not_ge,sub_zero]
    have hs' : 1/2 ≤ s := by
      by_contra! h
      have h₁ : c ≤ -4/5 := by nlinarith only [hc,h,hu,hs]
      have h₂ : 3/2 ≤ x := by unfold rr at *; nlinarith only [hr,hx]
      unfold D at he
      linarith only [he,mul_le_mul_of_nonpos_right h₂ hc.le,h₁,hs,(abs_le.mp ht).1]
    have hc' : -1 ≤ c := by nlinarith only [hu,sq_nonneg s]
    rw [ha]
    have h₃ := mul_le_mul_of_nonneg_right hn.1 hs
    unfold H D at *
    rw [abs_le] at herror ⊢
    exact ⟨by linarith only [hn],hn.2,⟨by linarith only [he,herror],by linarith only [he,herror]⟩,
      by linarith only [h₃,hs',hc']⟩

theorem radialPoint_ok {t : ℤ} {x a : ℝ} (ht : |(t:ℝ)| ≤ 11570000000)
    (hx : 0 ≤ x) (hr : (x+1/2)^2+1/4 = rr^2)
    (ha : 0 ≤ a) (ha' : a ≤ π) (he : support x 0 a=(t:ℝ)/D) :
    |((radialPoint t).1:ℝ)-D*cos a| ≤ 40 ∧ |((radialPoint t).2:ℝ)-D*sin a| ≤ 40 := by
  have hs := sin_nonneg_of_nonneg_of_le_pi ha ha'
  rw [support,zero_mul,add_zero,abs_of_nonneg hs] at he
  obtain ⟨h₁,h₂,h₃,h₄⟩ := radial_coordinates ht hx hr hs (sin_sq_add_cos_sq a) he
  exact decode ht h₁ h₂ (sin_sq_add_cos_sq a) h₃ h₄

private theorem bilinear {a b x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (ha : |a-D*x| ≤ 40) (hb : |b-D*y| ≤ 40) :
    |a*b-D^2*x*y| ≤ 100*D := by
  have h₁ := abs_le.mp (mul_bound ha hy)
  have h₂ := abs_le.mp (mul_bound hb hx)
  have h₃ := abs_le.mp (mul_bound ha hb)
  unfold D at *
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃]

theorem radialCheck_ok {t w c : ℤ} {x a g u : ℝ}
    (h : radialCheck t w c = true) (ht : |(t:ℝ)| ≤ 11570000000)
    (hw : |(w:ℝ)| ≤ 11570000000) (hc : |(c:ℝ)-D*cos u| ≤ 10) (hu : 0 ≤ u)
    (hx : 0 ≤ x) (hr : (x+1/2)^2+1/4=rr^2)
    (ha : 0 ≤ a) (hg : 0 ≤ g) (hmax : a+g ≤ π)
    (h₁ : support x 0 a=(t:ℝ)/D) (h₂ : support x 0 g=(w:ℝ)/D) :
    a+g ≤ u := by
  obtain ⟨ca,sa⟩ := radialPoint_ok ht hx hr ha (by linarith) h₁
  obtain ⟨cg,sg⟩ := radialPoint_ok hw hx hr hg (by linarith) h₂
  have h₃ := (abs_le.mp (bilinear (abs_cos_le_one _) (abs_cos_le_one _) ca cg)).2
  have h₄ := (abs_le.mp (bilinear (abs_sin_le_one _) (abs_sin_le_one _) sa sg)).1
  have h₅ : (c:ℝ)*D+300*D ≤ ((radialPoint t).1:ℝ)*(radialPoint w).1-
      (radialPoint t).2*((radialPoint w).2:ℝ) := by
    unfold radialCheck at h
    simp only [decide_eq_true_eq] at h
    unfold D
    exact_mod_cast h
  by_contra! hn
  have h₆ := cos_lt_cos_of_nonneg_of_le_pi hu hmax hn
  rw [cos_add] at h₆
  unfold D at *
  linarith only [h₃,h₄,h₅,h₆,(abs_le.mp hc).1]

end
end ElevenPilot.Turn
