module

public import DiskTwelveCore
public import Geometry

@[expose] public section

/-! ## Changing coordinates in a packing -/
namespace Twelve.TenArc
open Real Rigid
noncomputable section

theorem turn_packing {n : ℕ} {Q : Fin n → Square} {s : ℝ} (h : Packing Q s) (α : ℝ) :
    Packing (fun i => turn α (Q i)) s := by
  constructor
  · intro i p hp
    rw [← frame_inv α p] at hp
    rw [← norm_frame (-α) p]
    exact h.1 i _ ((turned_closed _ _ _).mp hp)
  · intro i j hij p hi hj
    rw [← frame_inv α p] at hi hj
    exact h.2 i j hij _ ((turned_inside _ _ _).mp hi) ((turned_inside _ _ _).mp hj)

theorem turn_turn (α β : ℝ) (q : Square) : turn α (turn β q) = turn (β+α) q := by
  simp [turn,sub_sub]

theorem turn_zero (q : Square) : turn 0 q = q := by simp [turn]

theorem center_turn (α : ℝ) (q : Square) : center (turn α q) = frame α (center q) := by
  simp only [center,turn,← frame_add]
  rw [neg_sub,sub_eq_add_neg]

theorem aligned_add_half_pi {q : Square} (h : aligned q) : aligned (turn (π/2) q) := by
  simpa only [aligned,turn,sin_sub,cos_sub,cos_pi_div_two,sin_pi_div_two,
    mul_zero, mul_one, add_zero, zero_add, zero_sub, neg_eq_zero, or_comm] using h

theorem aligned_sub_half_pi {q : Square} (h : aligned q) : aligned (turn (-(π/2)) q) := by
  simpa only [aligned,turn,sub_neg_eq_add,sin_add_pi_div_two,cos_add_pi_div_two,
    neg_eq_zero,or_comm] using h

theorem center_add_half_pi (q : Square) :
    center (turn (π/2) q) = ((center q).2,-(center q).1) := by simp [center_turn,frame]

theorem center_sub_half_pi (q : Square) :
    center (turn (-(π/2)) q) = (-(center q).2,(center q).1) := by simp [center_turn,frame]

theorem turn_ray (α t s : ℝ) (q : Square) :
    (turn α q).inside (ray s (t-α)) ↔ q.inside (ray s t) := by
  rw [← frame_ray,turned_inside]

/-- Rotate the local frame to the axes and use a quarter-turn choice to make
both center coordinates nonnegative. The two possible orders are retained. -/
theorem first_quadrant (q : Square) :
    ∃ α, aligned (turn α q) ∧
    (center (turn α q) = (|q.a|,|q.b|) ∨ center (turn α q) = (|q.b|,|q.a|)) := by
  have e : center (turn q.θ q) = (q.a,q.b) := by rw [center_turn,local_center]
  have h : aligned (turn q.θ q) := by simp [aligned,turn]
  rcases le_total 0 q.a with ha|ha <;> rcases le_total 0 q.b with hb|hb
  · exact ⟨q.θ,h,Or.inl (by rw [e,abs_of_nonneg ha,abs_of_nonneg hb])⟩
  · refine ⟨q.θ+ -(π/2),?_⟩
    rw [← turn_turn]
    exact ⟨aligned_sub_half_pi h,Or.inr (by rw [center_sub_half_pi,e,abs_of_nonneg ha,abs_of_nonpos hb])⟩
  · refine ⟨q.θ+π/2,?_⟩
    rw [← turn_turn]
    exact ⟨aligned_add_half_pi h,Or.inr (by rw [center_add_half_pi,e,abs_of_nonpos ha,abs_of_nonneg hb])⟩
  · refine ⟨q.θ+π/2+π/2,?_⟩
    rw [← turn_turn,← turn_turn]
    exact ⟨aligned_add_half_pi (aligned_add_half_pi h),Or.inl
      (by rw [center_add_half_pi,center_add_half_pi,e,abs_of_nonpos ha,abs_of_nonpos hb])⟩

end
end Twelve.TenArc
