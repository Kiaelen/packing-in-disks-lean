module

public import TenSpacing

@[expose] public section

/-!
# The only compatible neighbors are axial / corner and corner / axial

Four explicit interior overlap witnesses suffice. They are rational in the
coordinate frame whose positive horizontal ray bisects the first arc.
-/
namespace Twelve.TenArc
open Real Ten Rigid
noncomputable section

variable {q p : Square}

theorem diag_left {c : ℝ} (h : Diagonal q c) (x y : ℝ) :
    q.inside (x,y) ↔ |x*u - y*u - c| < 1/2 ∧ |y*u + x*u - c| < 1/2 := by
  rw [← turned_inside (-(π/4)),aligned_inside h.2,h.1]
  simp only [frame,cos_neg,sin_neg,cos_pi_div_four,sin_pi_div_four,u,mul_neg,
    ← sub_eq_add_neg,sub_neg_eq_add]

theorem diag_right {c : ℝ} (h : Diagonal (turn (π/4) p) c) :
    center p = (c,c) ∧ aligned p := by
  simpa only [Diagonal,turn_turn,add_neg_cancel,turn_zero] using h

theorem noncorner_left (h : Axial q ∨ Diagonal q u) :
    q.inside (119/100,49/100) := by
  obtain ⟨hl,hu⟩ := u_approx
  rcases h with ⟨d,⟨hd,hL⟩,hc,ha⟩|h
  · rw [aligned_inside ha,hc]
    have hd' : d ≤ 8/5 := hL.trans facts.2.1.le
    norm_num [abs_lt]
    constructor <;> linarith
  · rw [diag_left h]
    rw [abs_lt,abs_lt]
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem noncorner_right (h : Axial (turn (π/4) p) ∨ Diagonal (turn (π/4) p) u) :
    p.inside (119/100,49/100) := by
  obtain ⟨hl,hu⟩ := u_approx
  rcases h with ⟨d,⟨hd,hL⟩,hc,ha⟩|h
  · rw [← turned_inside (π/4),aligned_inside ha,hc]
    have hd' : d ≤ 8/5 := hL.trans facts.2.1.le
    simp only [frame,abs_lt,show cos (π/4) = u from cos_pi_div_four,
      show sin (π/4) = u from sin_pi_div_four]
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · obtain ⟨hc,ha⟩ := diag_right h
    rw [aligned_inside ha,hc]
    simp only [abs_lt]
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem alternate (h : ∀ z, q.inside z → ¬p.inside z) (hl : Node q)
    (hr : Node (turn (π/4) p)) :
    (Axial q ∧ Diagonal (turn (π/4) p) 1) ∨
    (Diagonal q 1 ∧ Axial (turn (π/4) p)) := by
  have hn (hq : Axial q ∨ Diagonal q u)
      (hp : Axial (turn (π/4) p) ∨ Diagonal (turn (π/4) p) u) : False :=
    h _ (noncorner_left hq) (noncorner_right hp)
  obtain ⟨hu',hu⟩ := u_approx
  unfold Node at hl hr
  rw [← or_assoc] at hl hr
  rcases hl with hl|hl <;> rcases hr with hr|hr
  · exact (hn hl hr).elim
  · rcases hl with hl|hl
    · exact Or.inl ⟨hl,hr⟩
    exfalso
    obtain ⟨hc,ha⟩ := diag_right hr
    apply h (1,3/5)
    · rw [diag_left hl,abs_lt,abs_lt]
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
    · rw [aligned_inside ha,hc]
      norm_num
  · rcases hr with hr|hr
    · exact Or.inr ⟨hl,hr⟩
    exfalso
    obtain ⟨hc,ha⟩ := diag_right hr
    apply h (11/10,3/10)
    · rw [diag_left hl,abs_lt,abs_lt]
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
    · rw [aligned_inside ha,hc]
      simp only [abs_lt]
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · exfalso
    obtain ⟨hc,ha⟩ := diag_right hr
    apply h (124/100,51/100)
    · rw [diag_left hl,abs_lt,abs_lt]
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
    · rw [aligned_inside ha,hc]
      norm_num

theorem axial_ne_corner (ha : Axial q) (hc : Diagonal q 1) : False := by
  obtain ⟨_,_,_,hal⟩ := ha
  obtain ⟨_,s⟩ := hc
  have hbad : ¬aligned q := by
    rw [aligned,turn] at s
    simp only [sub_neg_eq_add,sin_add,cos_add,show cos (π/4) = u from cos_pi_div_four,
      show sin (π/4) = u from sin_pi_div_four] at s
    intro h
    have hh := Real.sin_sq_add_cos_sq q.θ
    rcases s with s|s <;> rcases h with h|h <;> rw [h] at s hh <;>
      simp only [zero_mul,zero_add,add_zero,zero_sub,sub_zero,neg_eq_zero,
        mul_eq_zero,or_iff_left u_pos.ne'] at s <;> nlinarith
  exact hbad hal

end
end Twelve.TenArc
