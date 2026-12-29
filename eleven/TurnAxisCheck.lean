module
public import TurnArithmetic
public import TurnAxis
@[expose] public section

namespace ElevenPilot.Turn
open Real
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 2048

theorem axisB_bounds {t : ℤ} {v : ℝ}
    (hv : 0 ≤ v) (he : (|(t:ℝ)/D+1/2|+1/2)^2+v^2=rr^2) :
    D*(v-1) < (axisB t:ℝ) ∧ |(axisB t:ℝ)| ≤ 13000000000 := by
  let a := |t+half|+half
  have hu : (a:ℝ)=D*(|(t:ℝ)/D+1/2|+1/2) := by
    unfold a half
    push_cast
    have h₁ : |(t:ℝ)+5000000000|=D*|(t:ℝ)/D+1/2| := by
      rw [show (t:ℝ)+5000000000=D*((t:ℝ)/D+1/2) by unfold D; ring,
        abs_mul,abs_of_pos (by norm_num [D] : 0 < D)]
    rw [h₁,mul_add]
    unfold D
    ring
  have hz : ((rad*rad-a*a:ℤ):ℝ)=(D*v)^2 := by
    push_cast
    rw [hu]
    unfold rad D rr at *
    norm_num
    linarith only [he]
  obtain ⟨hl,hh⟩ := root_fit (x:=D*v) (by unfold D; positivity) hz
  have hm : v ≤ rr := by
    have hrr : 0 ≤ rr := by norm_num [rr]
    apply (sq_le_sq₀ hv hrr).mp
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq he
  change D*(v-1) < ((root (rad*rad-a*a)+1-scale:ℤ):ℝ) ∧
    |((root (rad*rad-a*a)+1-scale:ℤ):ℝ)| ≤ _
  rw [abs_le]
  unfold scale
  push_cast
  unfold D rr at *
  exact ⟨by linarith only [hh],by linarith only [hv,hh],by linarith only [hl,hm]⟩

private theorem axisBranch_ok {a b w c s : ℤ} {u v : ℝ}
    (h : axisBranch a b w c s = true) (ha : |(a:ℝ)| ≤ 22000000000)
    (hb : |(b:ℝ)| ≤ 13000000000)
    (hc : |(c:ℝ)-D*cos u| ≤ 10) (hs : |(s:ℝ)-D*sin u| ≤ 10)
    (hu : 0 ≤ u) (hv : v < π) (he : (w:ℝ) < a*cos v+b*sin v) :
    v ≤ u := by
  simp only [axisBranch,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨h₁,h₂⟩|⟨h₃,h₄⟩
  · have he' : (a:ℝ)*c+b*s+40*D ≤ w*D := by unfold D; exact_mod_cast h₁
    have hf : (a:ℝ)*cos u+b*sin u ≤ w := by
      have h₅ := (abs_le.mp (mul_bound ha hc)).1
      have h₆ := (abs_le.mp (mul_bound hb hs)).1
      unfold D at *
      linarith only [he',h₅,h₆]
    refine span_bound hu hv hf ?_ he
    rcases h₂ with ⟨hz,hz'⟩|⟨hz,hz'⟩
    · exact .inl ⟨by exact_mod_cast hz,by exact_mod_cast hz'⟩
    · have hd : 40*D ≤ (a:ℝ)*s-b*c := by unfold D; exact_mod_cast hz'
      have h₅ := (abs_le.mp (mul_bound ha hs)).2
      have h₆ := (abs_le.mp (mul_bound hb hc)).1
      unfold D at *
      exact .inr ⟨by exact_mod_cast hz,by linarith only [hd,h₅,h₆]⟩
  · exact span_ball (by exact_mod_cast h₃) (by exact_mod_cast h₄) he

theorem axisCheck_ok {t w c s : ℤ} {u v d : ℝ}
    (h : axisCheck t w c s = true) (ht : |(t:ℝ)| ≤ 11570000000)
    (hc : |(c:ℝ)-D*cos u| ≤ 10) (hs : |(s:ℝ)-D*sin u| ≤ 10)
    (hu : 0 ≤ u) (hv : v < π)
    (hd : 0 ≤ d) (hR : (|(t:ℝ)/D+1/2|+1/2)^2+d^2=rr^2)
    (h₁ : (w:ℝ)/D ≤ ((t:ℝ)/D)*cos v+(d-1)*sin v)
    (h₂ : (w:ℝ)/D ≤ ((t:ℝ)/D+1)*cos v+(d-1)*sin v) :
    v ≤ u := by
  by_contra! hn
  have hsv := sin_pos_of_pos_of_lt_pi (hu.trans_lt hn) hv
  obtain ⟨hb,hb'⟩ := axisB_bounds hd hR
  have hmul := mul_lt_mul_of_pos_right hb hsv
  have h₃ : (w:ℝ) < t*cos v+(axisB t)*sin v := by
    unfold D at *
    linarith only [hmul,h₁]
  have h₄ : (w:ℝ) < ((t+scale:ℤ):ℝ)*cos v+(axisB t)*sin v := by
    unfold scale
    push_cast
    unfold D at *
    linarith only [hmul,h₂]
  simp only [axisCheck,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with (h|h)|⟨⟨⟨ha,hb⟩,hz⟩,hw⟩
  · exact (axisBranch_ok h (by linarith only [ht]) hb' hc hs hu hv h₃).not_gt hn
  · have ht' : |((t+scale:ℤ):ℝ)| ≤ 22000000000 := by
      unfold scale
      push_cast
      rw [abs_le] at ht ⊢
      constructor <;> linarith only [ht]
    exact (axisBranch_ok h ht' hb' hc hs hu hv h₄).not_gt hn
  · have hz' : (axisB t:ℝ) ≤ w := by exact_mod_cast hz
    have hw' : (0:ℝ) ≤ w := by exact_mod_cast hw
    have hle := (mul_le_mul_of_nonneg_right hz' hsv.le).trans
      (mul_le_of_le_one_right hw' (sin_le_one v))
    rcases le_total 0 (cos v) with e|e
    · have hq : (t:ℝ) ≤ 0 := by exact_mod_cast ha
      linarith only [h₃,hle,mul_nonpos_of_nonpos_of_nonneg hq e]
    · have hq : (0:ℝ) ≤ ((t+scale:ℤ):ℝ) := by exact_mod_cast (show (0:ℤ) ≤ t+scale by omega)
      linarith only [h₄,hle,mul_nonpos_of_nonneg_of_nonpos hq e]

end
end ElevenPilot.Turn
