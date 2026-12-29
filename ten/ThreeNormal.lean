module
public import ThreeSat
@[expose] public section

namespace Twelve.Three
open Real
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

private theorem sep_aux {q o : Square} (hd : ∀ p, q.inside p → ¬o.inside p) :
    ∃ α : ℝ, q.a*cos α + q.b*sin α + (|cos α|+|sin α|)/2 ≤
      o.a*cos (α-(o.θ-q.θ))+o.b*sin (α-(o.θ-q.θ)) -
        (|cos (α-(o.θ-q.θ))|+|sin (α-(o.θ-q.θ))|)/2 := by
  have e := sat hd
  simp only [le_abs] at e
  generalize hδ : o.θ-q.θ = δ at *
  rcases e with (h|h)|(h|h)|(h|h)|(h|h)
  case' inl.inl => refine ⟨0,?_⟩
  case' inl.inr => refine ⟨π,?_⟩
  case' inr.inl.inl => refine ⟨π/2,?_⟩
  case' inr.inl.inr => refine ⟨-(π/2),?_⟩
  case' inr.inr.inl.inl => refine ⟨δ+0,?_⟩; rw [add_sub_cancel_left]
  case' inr.inr.inl.inr => refine ⟨δ+π,?_⟩; rw [add_sub_cancel_left]
  case' inr.inr.inr.inl => refine ⟨δ+π/2,?_⟩; rw [add_sub_cancel_left]
  case' inr.inr.inr.inr => refine ⟨δ+(-(π/2)),?_⟩; rw [add_sub_cancel_left]
  all_goals simp [cos_sub,sin_sub,cos_add,sin_add]; linarith only [h]

theorem normal {q o : Square} (hd : ∀ p, q.inside p → ¬o.inside p) :
    ∃ α : ℝ, (-3*π/4 ≤ α ∧ α < 5*π/4) ∧
      q.a*cos α + q.b*sin α + (|cos α|+|sin α|)/2 ≤
      o.a*cos (q.θ+α-o.θ)+o.b*sin (q.θ+α-o.θ) -
        (|cos (q.θ+α-o.θ)|+|sin (q.θ+α-o.θ)|)/2 := by
  obtain ⟨α,hα⟩ := sep_aux hd
  obtain ⟨m,⟨hl,hu⟩,_⟩ := existsUnique_sub_zsmul_mem_Ico (show 0 < 2*π by positivity) α (-3*π/4)
  simp only [zsmul_eq_mul] at hl hu
  refine ⟨α-m*(2*π),⟨hl,by linarith only [hu]⟩,?_⟩
  rw [show q.θ+(α-m*(2*π))-o.θ = α-(o.θ-q.θ)-m*(2*π) by ring]
  simpa only [cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi] using hα

theorem min_height {q : Square}
    (hq : 0 ≤ q.a ∧ q.a ≤ 80657/100000 ∧ 0 ≤ q.b ∧ q.b ≤ 80657/100000) (α : ℝ) :
    -(49:ℝ)/100 ≤ q.a*cos α + q.b*sin α + (|cos α|+|sin α|)/2 := by
  have bnd (a c : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 80657/100000) :
      -(80657:ℝ)/100000 * |c| ≤ a*c := by
    have e := mul_nonneg ha (sub_nonneg.mpr (neg_le_abs c))
    linarith only [e, mul_le_mul_of_nonneg_right ha' (abs_nonneg c)]
  have h : |cos α| + |sin α| ≤ 3/2 := by
    nlinarith only [sq_nonneg (|cos α|-|sin α|),sq_abs (cos α),sq_abs (sin α),sin_sq_add_cos_sq α]
  linarith only [bnd _ (cos α) hq.1 hq.2.1, bnd _ (sin α) hq.2.2.1 hq.2.2.2, h]
