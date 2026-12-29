module

public import DiskTwelveCore
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Minimum of weighted one-norms under a common planar rotation

Choose residues in the first quadrant and rotate the entire family,
in the descending direction, until a vector hits a coordinate axis.
Within that chamber the objective is a single sinusoid. Its value at
the first axis hit is at most the original objective.
-/
namespace ElevenPilot
open Real Finset
noncomputable section

def taxi (r t : ℝ) := r*(|cos t|+|sin t|)

theorem taxi_period (r : ℝ) : Function.Periodic (taxi r) (π/2) := by
  intro z
  rw [taxi,taxi,cos_add_pi_div_two,sin_add_pi_div_two,abs_neg,add_comm |sin z|]

theorem taxi_zero (r : ℝ) : taxi r 0 = r := by simp [taxi]

private theorem taxi_rotation (r t z : ℝ) (ht : 0 ≤ t ∧ t ≤ π/2)
    (hz : 0 ≤ t+z ∧ t+z ≤ π/2) :
    taxi r (t+z) = taxi r t*cos z + r*(cos t-sin t)*sin z := by
  have hc (x : ℝ) (h : 0 ≤ x ∧ x ≤ π/2) : |cos x| = cos x :=
    abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [h.1,pi_pos],h.2⟩)
  have hs (x : ℝ) (h : 0 ≤ x ∧ x ≤ π/2) : |sin x| = sin x :=
    abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi h.1 (by linarith [h.2,pi_pos]))
  rw [taxi,taxi,hc _ hz,hs _ hz,hc _ ht,hs _ ht,cos_add,sin_add]
  ring

theorem taxi_min {ι : Type} [Fintype ι] [Nonempty ι]
    (a θ : ι → ℝ) (t : ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∃ j, ∑ i, taxi (a i) (θ i-θ j) ≤ ∑ i, taxi (a i) (θ i-t) := by
  classical
  have reduce (i : ι) : ∃ d : ℝ, (0 ≤ d ∧ d ≤ π/2) ∧
      ∀ r z, taxi r (d+z) = taxi r (θ i-t+z) := by
    obtain ⟨k,h,_⟩ := existsUnique_sub_zsmul_mem_Ico
      (show 0 < π/2 by positivity) (θ i-t) 0
    simp only [Set.mem_Ico,zero_add] at h
    refine ⟨θ i-t-k • (π/2),⟨h.1,h.2.le⟩,?_⟩
    intro r z
    rw [sub_add_eq_add_sub]
    exact ((taxi_period r).zsmul k).sub_eq _
  choose d hd he using reduce
  let F := ∑ i, taxi (a i) (d i)
  let G := ∑ i, a i*(cos (d i)-sin (d i))
  have hf : 0 ≤ F := sum_nonneg fun i _ => mul_nonneg (ha i) (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hF : (∑ i, taxi (a i) (θ i-t)) = F := by
    apply sum_congr rfl
    intro i _
    simpa only [add_zero] using (he i (a i) 0).symm
  have choose_shift (j : ι) (z : ℝ) (hz : ∀ i, 0 ≤ d i+z ∧ d i+z ≤ π/2)
      (hj : d j+z=0 ∨ d j+z=π/2) (hg : G*sin z ≤ 0) :
      ∑ i, taxi (a i) (θ i-θ j) ≤ F := by
    have hsum : (∑ i, taxi (a i) (θ i-θ j)) = F*cos z + G*sin z := by
      unfold F G
      rw [sum_mul,sum_mul,←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [← taxi_rotation (a i) (d i) z (hd i) (hz i),he i]
      have hj' := he j (a i) (θ i-θ j+z)
      rw [show d j+(θ i-θ j+z) = (θ i-θ j)+(d j+z) by ring,
        show θ j-t+(θ i-θ j+z) = θ i-t+z by ring] at hj'
      rcases hj with h | h
      · rwa [h,add_zero] at hj'
      · rwa [h,taxi_period (a i) _] at hj'
    rw [hsum]
    exact (add_le_of_nonpos_right hg).trans (mul_le_of_le_one_right hf (cos_le_one _))
  rw [hF]
  rcases le_total 0 G with h | h
  · obtain ⟨j,_,hj⟩ := exists_min_image univ d univ_nonempty
    refine ⟨j,choose_shift j (-d j) ?_ (.inl (add_neg_cancel _)) ?_⟩
    · intro i
      exact ⟨by linarith only [hj i (mem_univ i)],by linarith only [(hd j).1,(hd i).2]⟩
    · rw [sin_neg]
      exact mul_nonpos_of_nonneg_of_nonpos h (neg_nonpos.mpr
        (sin_nonneg_of_nonneg_of_le_pi (hd j).1 (by linarith [(hd j).2,pi_pos])))
  · obtain ⟨j,_,hj⟩ := exists_max_image univ d univ_nonempty
    refine ⟨j,choose_shift j (π/2-d j) ?_ (.inr (by ring)) ?_⟩
    · intro i
      exact ⟨by linarith only [(hd i).1,(hd j).2],by linarith only [hj i (mem_univ i)]⟩
    · exact mul_nonpos_of_nonpos_of_nonneg h (sin_nonneg_of_nonneg_of_le_pi
        (by linarith [(hd j).2]) (by linarith [(hd j).1,pi_pos]))

theorem taxi_min3 (a b c α β γ t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    min (a + taxi b (β-α)+taxi c (γ-α))
      (min (taxi a (α-β)+b+taxi c (γ-β)) (taxi a (α-γ)+taxi b (β-γ)+c)) ≤
      taxi a (α-t)+taxi b (β-t)+taxi c (γ-t) := by
  obtain ⟨j,h⟩ := taxi_min ![a,b,c] ![α,β,γ] t (by intro i; fin_cases i <;> simp [ha,hb,hc])
  simp only [Fin.sum_univ_succ,Matrix.cons_val_zero,
    Matrix.cons_val_succ,← add_assoc] at h
  fin_cases j <;> simp [taxi_zero] at h
  · exact min_le_of_left_le h
  · exact min_le_of_right_le (min_le_of_left_le h)
  · exact min_le_of_right_le (min_le_of_right_le h)

theorem taxi_min4 (a b c d α β γ δ t : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    min (a + taxi b (β-α)+taxi c (γ-α)+taxi d (δ-α))
      (min (taxi a (α-β)+b+taxi c (γ-β)+taxi d (δ-β))
        (min (taxi a (α-γ)+taxi b (β-γ)+c+taxi d (δ-γ))
          (taxi a (α-δ)+taxi b (β-δ)+taxi c (γ-δ)+d))) ≤
      taxi a (α-t)+taxi b (β-t)+taxi c (γ-t)+taxi d (δ-t) := by
  obtain ⟨j,h⟩ := taxi_min ![a,b,c,d] ![α,β,γ,δ] t (by intro i; fin_cases i <;> simp [ha,hb,hc,hd])
  simp only [Fin.sum_univ_succ,Matrix.cons_val_zero,
    Matrix.cons_val_succ,← add_assoc] at h
  fin_cases j <;> simp [taxi_zero] at h
  · exact min_le_of_left_le h
  · exact min_le_of_right_le (min_le_of_left_le h)
  · exact min_le_of_right_le (min_le_of_right_le (min_le_of_left_le h))
  · exact min_le_of_right_le (min_le_of_right_le (min_le_of_right_le h))

end
end ElevenPilot
