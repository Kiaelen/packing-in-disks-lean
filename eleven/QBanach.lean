module
public import Quadratic

@[expose] public section
namespace Quadratic
noncomputable section
open Finset Metric Function
open scoped NNReal
set_option maxHeartbeats 1200000
variable {n : ℕ} {p : System n} {b : Mat n} {m : ℤ}

def step (p : System n) (b : Mat n) (m : ℤ) (x : Vec n) : Vec n :=
  fun i => x i - linear b (val p x) i / m

theorem nonlinear_error (H : Certified p b m) {x y : Vec n}
    (hx : x ∈ cube n) (hy : y ∈ cube n) (i : Fin n) :
    |linear b (fun j => evalQ x (p.q j) - evalQ y (p.q j)) i| ≤
      ((m:ℝ)/16)*(2*dist x y) := by
  rw [linear_apply]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (H.bounds i).2.1 (by positivity)))
  rw [budget,total_sum,Int.cast_sum,sum_mul]
  apply sum_le_sum
  intro j _
  rw [abs_mul,Int.cast_mul,Int.cast_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (evalQ_lip hx hy _) (abs_nonneg _)

theorem correction (p : System n) (b : Mat n) (m : ℤ) (hm : 0 < m) (x y : Vec n) (i : Fin n) :
    (m:ℝ) * (step p b m x i - step p b m y i) =
      (m:ℝ)*(x-y) i - linear b (linear p.a (x-y)) i -
        linear b (fun j => evalQ x (p.q j) - evalQ y (p.q j)) i := by
  have he : val p x - val p y = linear p.a (x-y) +
      (fun j => evalQ x (p.q j) - evalQ y (p.q j)) := by
    rw [map_sub]
    funext j
    simp only [val,Pi.sub_apply,Pi.add_apply]
    ring
  have he' := congrArg (fun v => linear b v i) he
  simp only [map_sub,map_add,Pi.sub_apply,Pi.add_apply] at he'
  have hp : (m:ℝ) ≠ 0 := by positivity
  unfold step
  rw [map_sub,map_sub,Pi.sub_apply,Pi.sub_apply]
  field_simp
  linarith only [he']

theorem step_lipschitz (H : Certified p b m) {x y : Vec n}
    (hx : x ∈ cube n) (hy : y ∈ cube n) :
    dist (step p b m x) (step p b m y) ≤ (1/4)*dist x y := by
  have hp : (0:ℝ) < m := by exact_mod_cast H.pos
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  rw [Real.dist_eq]
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp,← abs_mul,correction p b m H.pos,abs_of_pos hp]
  have aux := linear_error H (x-y) i
  rw [dist_zero_right,← dist_eq_norm] at aux
  exact (abs_sub _ _).trans ((add_le_add aux (nonlinear_error H hx hy i)).trans (by
    apply le_of_eq; ring))

theorem evalQ_zero (l : List (Term n)) : evalQ 0 l = 0 := by
  induction l with
  | nil => rfl
  | cons t l ih => obtain ⟨a,i,j⟩ := t; simp [evalQ,ih]

theorem step_zero (H : Certified p b m) : dist (step p b m 0) 0 ≤ 3/4 := by
  have hp : (0:ℝ) < m := by exact_mod_cast H.pos
  apply (dist_pi_le_iff (by norm_num)).mpr
  intro i
  have hz : |linear b (val p 0) i| = (drift p b i:ℝ) := by
    simp only [linear_apply,val,evalQ_zero,Pi.zero_apply,mul_zero,sum_const_zero,add_zero,
      drift,total_sum,Int.cast_abs,Int.cast_sum,Int.cast_mul]
  rw [Real.dist_eq,Pi.zero_apply,sub_zero,step,Pi.zero_apply,zero_sub,abs_neg,
    abs_div,abs_of_pos hp,hz,div_le_iff₀ hp]
  linarith [(H.bounds i).2.2]

theorem step_maps (H : Certified p b m) : Set.MapsTo (step p b m) (cube n) (cube n) := by
  intro x hx
  have hz : (0 : Vec n) ∈ cube n := mem_closedBall_self (by norm_num)
  apply mem_closedBall.mpr
  refine (dist_triangle _ (step p b m 0) _).trans ?_
  linarith only [step_lipschitz H hx hz,step_zero H,show dist x 0 ≤ 1 from hx]

theorem step_iff (H : Certified p b m) (x : Vec n) :
    IsFixedPt (step p b m) x ↔ val p x = 0 := by
  constructor
  · intro h
    apply preconditioner_injective H
    rw [map_zero]
    funext i
    have e : x i - linear b (val p x) i / m = x i := congrFun h i
    have hp : (m:ℝ) ≠ 0 := by exact_mod_cast H.pos.ne'
    field_simp at e
    simp only [Pi.zero_apply]
    linarith only [e]
  · intro h
    funext i
    simp [step,h]

theorem exact_root (H : Certified p b m) : ∃! x : Vec n, x ∈ cube n ∧ val p x = 0 := by
  have hz : (0 : Vec n) ∈ cube n := mem_closedBall_self (by norm_num)
  have hc : ContractingWith (1/4 : ℝ≥0) ((step_maps H).restrict _ _ _) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    simp only [Subtype.dist_eq,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat,Set.MapsTo.restrict]
    exact step_lipschitz H x.property y.property
  obtain ⟨x,hx,he,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    (step_maps H) hc hz (edist_ne_top _ _)
  refine ⟨x,⟨hx,(step_iff H x).mp he⟩,?_⟩
  rintro y ⟨hy,he'⟩
  have aux := step_lipschitz H hy hx
  rw [(step_iff H y).mpr he',he] at aux
  exact dist_eq_zero.mp (by linarith [show 0 ≤ dist y x from dist_nonneg])

end
end Quadratic
