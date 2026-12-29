module
public import StableRows
public import SparseData

@[expose] public section
/-! ## Reduction from the full chart to the small-motion estimate -/
namespace LocalEleven.Affine
open Quadratic Multiplier ElevenRoot SquareGrid
noncomputable section
set_option maxHeartbeats 3000000

def Witness (j : Fin 31) (s : ℤ) : Prop :=
  ∃ b : Table 33 31, b.a = W.a ∧ b.q = W.q ∧ b.directed tariff j s = true

def All : Prop := ∀ j, Witness j target ∧ Witness j (-target)

theorem Witness.bound {j : Fin 31} {s : ℤ} (v : Witness j s)
    (x : Vec 31) (hx : ∀ i, |x i| ≤ 1/32) (hm : 0 < dist x 0)
    (hp : ∀ i, -(tariff i:ℝ)*dist x 0 ≤ W.gap x i) :
    -|(s:ℝ)| * dist x 0 < (s:ℝ)*x j := by
  obtain ⟨b,ha,hq,ok⟩ := v
  have he : ∀ i, 0 ≤ tariff i := by intro i; unfold tariff; split <;> norm_num
  apply b.signed_bound tariff x ok hx he _ hm
  intro i
  rw [Table.gap,ha,hq]
  exact hp i

theorem impossible (certified : All)
    (x : Vec 31) (hx : ∀ i, |x i| ≤ 1/32) (hm : 0 < dist x 0)
    (hp : ∀ i, -(tariff i:ℝ)*dist x 0 ≤ W.gap x i) : False := by
  have hs : (0:ℝ) < target := by norm_num [target]
  apply lt_irrefl (dist x 0)
  apply (dist_pi_lt_iff hm).mpr
  intro j
  have hl := (certified j).1.bound x hx hm hp
  have hu := (certified j).2.bound x hx hm hp
  rw [abs_of_pos hs] at hl
  rw [Int.cast_neg,abs_neg,abs_of_pos hs] at hu
  rw [Real.dist_eq,Pi.zero_apply,sub_zero,abs_lt]
  constructor <;> apply lt_of_mul_lt_mul_left _ hs.le <;> linarith only [hl,hu]

theorem small_motion (certified : All) {t : Vec 26} {ds : Moves} {h r : ℝ}
    (he : Enclosed t) (hc : Contacts t) (g : Within ds) (hh : Height h)
    (hp : Packing (moved t h ds) 1 r) (hr : t 25 ≤ r) (upper : r ≤ 2.21386685) :
    size ds ≤ 1/100000 := by
  by_contra! ha
  have hm : 0 < size ds := by linarith only [ha]
  have ht : 2.2138668461 < t 25 := by linarith only [(radius_bounds he).1]
  have hb : r^2-(t 25)^2 ≤ 0.000000018 := by
    have hr2 := pow_le_pow_left₀ hp.1 upper 2
    have ht2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.2138668461) ht.le 2
    linarith only [hr2,ht2]
  apply impossible certified (vecMove ds) (vec_bound g) hm
  intro i
  change -(tariff i:ℝ)*size ds ≤ _
  apply le_trans _ (stable_wide he hc g hh hp hr i)
  by_cases hw : i.val < 10
  · norm_num only [tariff,hw,ite_true,wideFee,Int.cast_ofNat]
    linarith only [hb,ha]
  simp [tariff,hw,wideFee]

end
end LocalEleven.Affine
