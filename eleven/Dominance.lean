module
public import Multiplier

@[expose] public section
namespace Multiplier.Table
open Finset Quadratic
noncomputable section
set_option maxHeartbeats 2400000

variable {k n : ℕ} (b : Table k n) (x : Vec n) {e K : ℤ}

theorem sym :
    2*(∑ i, ∑ j, (b.mat i j:ℝ)*x i*x j) = ∑ i, ∑ j, (b.symm i j:ℝ)*x i*x j := by
  rw [two_mul]
  simp only [symm,Int.cast_add,add_mul,sum_add_distrib]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

private theorem off_sym (i j : Fin n) : b.off i j = b.off j i := by
  simp only [off,symm,add_comm (b.mat i j),eq_comm (a:=i) (b:=j)]

private theorem estimate (i j : Fin n) :
    (b.symm i j:ℝ)*x i*x j ≤
      (if j=i then (b.symm i i:ℝ)*(x i)^2 else 0) +
        ((b.off i j:ℝ)*(x i)^2+(b.off j i:ℝ)*(x j)^2)/2 := by
  rw [b.off_sym j i]
  by_cases h : j=i
  · subst j
    simp [off,sq,mul_assoc]
  simp only [ite_eq_right h,off,ite_eq_right (Ne.symm h),Int.cast_abs,zero_add]
  rcases le_total 0 (b.symm i j:ℝ) with u|u
  · rw [abs_of_nonneg u]
    linarith only [mul_nonneg u (sq_nonneg (x i-x j))]
  · rw [abs_of_nonpos u]
    linarith only [mul_nonpos_of_nonpos_of_nonneg u (sq_nonneg (x i+x j))]

theorem dominance :
    2*(∑ i, ∑ j, (b.mat i j:ℝ)*x i*x j) + ∑ i, (b.extra i:ℝ)*(x i)^2 ≤
      ∑ i, (b.diag i:ℝ)*(x i)^2 := by
  rw [b.sym x]
  have hs := sum_le_sum (s:=univ) (fun i _ =>
    sum_le_sum (s:=univ) (fun j _ => b.estimate x i j))
  simp only [sum_add_distrib,Fintype.sum_ite_eq',← sum_div] at hs
  have hh : (∑ i, ∑ j, (b.off j i:ℝ)*(x j)^2) = ∑ j, ∑ i, (b.off j i:ℝ)*(x j)^2 := sum_comm
  rw [hh] at hs
  simp only [diag,total_sum,Int.cast_add,Int.cast_sum,add_mul,sum_mul,sum_add_distrib]
  linarith only [hs]

theorem lower (ok : ∀ r, b.rowOK r = true) (hx : ∀ i, |x i| ≤ 1/32)
    (he : 0 ≤ e) (hp : ∀ r, -(e:ℝ)*dist x 0 ≤ b.gap x r) :
    -(e:ℝ)*(total (fun r => b.p r + b.d r):ℝ)*dist x 0 ≤
      ∑ r, b.weight x r * b.gap x r := by
  rw [total_sum,Int.cast_sum,mul_sum,sum_mul]
  apply sum_le_sum
  intro r _
  have hd := abs_le.mp (b.bound_drift x (ok r) hx)
  have a := ok r
  rw [rowOK,decide_eq_true_eq] at a
  have h1 := (Int.cast_le (R:=ℝ)).mpr a.1
  have h2 : 0 ≤ b.weight x r := by unfold weight; linarith only [hd,h1]
  have h3 : b.weight x r ≤ ((b.p r+b.d r:ℤ):ℝ) := by
    rw [Int.cast_add,weight]; linarith only [hd]
  have h4 := mul_le_mul_of_nonpos_right h3
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Int.cast_nonneg (R:=ℝ) he))
      (dist_nonneg : 0 ≤ dist x 0))
  linarith only [h4,mul_le_mul_of_nonneg_left (hp r) h2]

theorem upper (ok : ∀ r, b.rowOK r = true) (hx : ∀ i, |x i| ≤ 1/32) :
    2*(∑ r, b.weight x r * b.gap x r) ≤
      2*((total (fun i => |b.res i|):ℝ)*dist x 0) + ∑ i, (b.diag i:ℝ)*(x i)^2 := by
  have eq : (∑ r, b.weight x r*b.gap x r) =
      (∑ r, (b.p r:ℝ)*Cone.dot (b.a r) x) +
      (∑ r, ((b.p r:ℝ)*evalQ x (b.q r)+Cone.dot (b.t r) x*Cone.dot (b.a r) x))+
      (∑ r, Cone.dot (b.t r) x*evalQ x (b.q r)) := by
    simp only [← sum_add_distrib]
    apply sum_congr rfl
    intro r _
    unfold weight gap
    ring
  have h : (∑ i, (b.res i:ℝ)*x i) ≤ (total (fun i => |b.res i|):ℝ)*dist x 0 := by
    rw [total_sum,Int.cast_sum,sum_mul]
    apply sum_le_sum
    intro i _
    have g : |x i| ≤ dist x 0 := by simpa using delta_bound x 0 i
    apply (le_abs_self _).trans
    rw [abs_mul,Int.cast_abs]
    exact mul_le_mul_of_nonneg_left g (abs_nonneg _)
  rw [eq,b.sum_linear,b.sum_quadratic]
  linarith only [h,b.sum_cubic x ok hx,b.dominance x]

theorem shrink (ok : ∀ r, b.rowOK r = true) (hc : ∀ i, b.colOK K i = true)
    (hK : 0 < K) (he : 0 ≤ e) (hcst : 20000*b.charge e < K)
    (hx : ∀ i, |x i| ≤ 1/32) (hp : ∀ r, -(e:ℝ)*dist x 0 ≤ b.gap x r) :
    dist x 0 ≤ 1/10000 := by
  by_contra! ha
  have hm : 0 < dist x 0 := by linarith only [ha]
  have hr : (0:ℝ)<K := Int.cast_pos.mpr hK
  have hu : (dist x 0)^2 ≤ ∑ i, (x i)^2 := by
    by_contra! h
    have hw : dist x 0 < dist x 0 := by
      apply (dist_pi_lt_iff hm).mpr
      intro i
      rw [Pi.zero_apply,Real.dist_eq,sub_zero]
      have e0 := (single_le_sum (f:=fun i => (x i)^2) (fun j _ => sq_nonneg (x j))
        (mem_univ i)).trans_lt h
      nlinarith only [e0,hm,sq_abs (x i)]
    exact (lt_irrefl _ hw)
  have hd : (∑ i, (b.diag i:ℝ)*(x i)^2) ≤ -(K:ℝ)*(dist x 0)^2 := by
    apply le_trans _ (mul_le_mul_of_nonpos_left hu (neg_nonpos.mpr hr.le))
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have h := hc i
    rw [colOK,decide_eq_true_eq] at h
    exact_mod_cast h
  have h1 := (Int.cast_lt (R:=ℝ)).mpr hcst
  simp only [charge,Int.cast_mul,Int.cast_add,Int.cast_ofNat] at h1
  have h2 := mul_lt_mul_of_pos_right h1 hm
  have h3 := mul_lt_mul_of_pos_left ha (mul_pos hr hm)
  linarith only [h2,h3,hd,b.upper x ok hx,b.lower x ok hx he hp]

end
end Multiplier.Table
