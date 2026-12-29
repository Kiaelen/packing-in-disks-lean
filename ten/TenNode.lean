module

public import TenTurn
public import TenArc

@[expose] public section

/-!
# Oriented descriptions of the equality cases

Node (turn α q) means that the radial direction α is the midpoint of
the occupied interval supplied below. The diagonal square then becomes
axis-aligned in the frame of angle α−π/4.
-/
namespace Twelve.TenArc
open Real Ten Rigid
noncomputable section

def Axial (q : Square) : Prop :=
  ∃ d ∈ Set.Icc (80657/100000 : ℝ) ((√17-1)/2), center q = (d,0) ∧ aligned q

def Diagonal (q : Square) (c : ℝ) : Prop :=
  center (turn (-(π/4)) q) = (c,c) ∧ aligned (turn (-(π/4)) q)

def Node (q : Square) : Prop := Axial q ∨ Diagonal q u ∨ Diagonal q 1

theorem node_exists (q : Square) (he : Extremal (max |q.a| |q.b|) (min |q.a| |q.b|)) :
    ∃ α, Node (turn α q) := by
  obtain ⟨α,ha,hc⟩ := first_quadrant q
  generalize hx : max |q.a| |q.b| = x at he
  generalize hy : min |q.a| |q.b| = y at he
  have hg : center (turn α q) = (x,y) ∨ center (turn α q) = (y,x) := by
    rw [← hx, ← hy]
    rcases le_total |q.a| |q.b| with h|h
    · rw [max_eq_right h,min_eq_left h]
      exact hc.symm
    · rw [max_eq_left h,min_eq_right h]
      exact hc
  rcases he with ⟨rfl,hlo,hhi⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rcases hg with hg|hg
    · exact ⟨α,Or.inl ⟨x,⟨hlo,hhi⟩,hg,ha⟩⟩
    · refine ⟨α+π/2,Or.inl ⟨x,⟨hlo,hhi⟩,?_⟩⟩
      rw [← turn_turn]
      exact ⟨by rw [center_add_half_pi,hg]; simp,aligned_add_half_pi ha⟩
  · refine ⟨α+π/4,Or.inr (Or.inl ?_)⟩
    rw [Diagonal,turn_turn,add_neg_cancel_right]
    exact ⟨hg.elim id id,ha⟩
  · refine ⟨α+π/4,Or.inr (Or.inr ?_)⟩
    rw [Diagonal,turn_turn,add_neg_cancel_right]
    exact ⟨hg.elim id id,ha⟩

theorem node_periodic (q : Square) : Function.Periodic (fun α => Node (turn α q)) (2*π) := by
  intro α
  have hc (p : Square) : center (turn (2*π) p) = center p := by simp [center_turn,frame]
  have ha (p : Square) : aligned (turn (2*π) p) ↔ aligned p := by simp [aligned,turn]
  have ht (p : Square) (x : ℝ) : turn x (turn (2*π) p) = turn (2*π) (turn x p) := by
    rw [turn_turn,turn_turn,add_comm x]
  dsimp only
  rw [← turn_turn]
  simp only [Node,Axial,Diagonal,ht _ (-(π/4)),hc,ha]

theorem circle_endpoints :
    r*sin (π/8) = 1/2 ∧ r*cos (π/8) = u+1/2 := by
  have hs : sin (π/8)^2 = (1-u)/2 := by
    have h : 0 ≤ (2:ℝ)-√2 := by nlinarith [sqrt_nonneg (2:ℝ),sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    rw [sin_pi_div_eight,div_pow,sq_sqrt h]
    unfold u
    ring
  have hc : cos (π/8)^2 = (1+u)/2 := by linarith [sin_sq_add_cos_sq (π/8)]
  have hs' : 0 ≤ sin (π/8) := sin_nonneg_of_nonneg_of_le_pi
    (by linarith [pi_pos]) (by linarith [pi_pos])
  have hc' : 0 ≤ cos (π/8) := cos_nonneg_of_mem_Icc
    ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  constructor
  · apply (sq_eq_sq₀ (mul_nonneg r_pos.le hs') (by norm_num)).mp
    rw [mul_pow,r_sq,hs]
    nlinarith [u_bounds.1]
  · apply (sq_eq_sq₀ (mul_nonneg r_pos.le hc') (by linarith [u_pos])).mp
    rw [mul_pow,r_sq,hc]
    nlinarith [u_bounds.1]

private theorem sin_increasing (a b : ℝ) (ha : -(π/2) ≤ a) (hab : a < b) (hb : b ≤ π/2) :
    r * sin a < r * sin b :=
  mul_lt_mul_of_pos_left (sin_lt_sin_of_lt_of_le_pi_div_two ha hb hab) r_pos

theorem axial_point (t : ℝ) (hl : -(π/8) < t) (hh : t < π/8) :
    u+1/2 < r * cos t ∧ r * cos t ≤ r ∧ |r * sin t| < 1/2 := by
  have ht : |t| < π/8 := abs_lt.mpr ⟨hl,hh⟩
  obtain ⟨hs,hc⟩ := circle_endpoints
  refine ⟨?_,?_,abs_lt.mpr ⟨?_,?_⟩⟩
  · rw [← hc,← cos_abs t]
    exact mul_lt_mul_of_pos_left
      (cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg t) (by linarith [pi_pos]) ht) r_pos
  · exact mul_le_of_le_one_right r_pos.le (cos_le_one t)
  · have h := sin_increasing _ _ (by linarith [pi_pos]) hl (by linarith [pi_pos])
    rw [sin_neg,mul_neg,hs] at h
    exact h
  · rw [← hs]
    exact sin_increasing _ _ (by linarith [pi_pos]) hh (by linarith [pi_pos])

theorem diagonal_point (t : ℝ) (hl : π/8 < t) (hh : t < 3*π/8) :
    1/2 < r * sin t ∧ r * sin t < u+1/2 := by
  obtain ⟨hs,hc⟩ := circle_endpoints
  constructor
  · rw [← hs]
    exact sin_increasing _ _ (by linarith [pi_pos]) hl (by linarith [pi_pos])
  · rw [← hc,← sin_pi_div_two_sub]
    exact sin_increasing _ _ (by linarith [pi_pos]) (by linarith) (by linarith [pi_pos])

theorem Diagonal.inside_ray {q : Square} {c : ℝ} (d : Diagonal q c)
    (hc : u ≤ c) (hc' : c ≤ 1) {t : ℝ} (hl : -(π/8) < t) (hh : t < π/8) :
    q.inside (ray r t) := by
  rw [← turn_ray (-(π/4)),aligned_inside d.2,d.1]
  dsimp only [ray]
  obtain ⟨ha,hb⟩ := diagonal_point (t - -(π/4)) (by linarith) (by linarith)
  obtain ⟨hd,he⟩ := diagonal_point (π/2-(t - -(π/4))) (by linarith) (by linarith)
  rw [sin_pi_div_two_sub] at hd he
  rw [abs_lt,abs_lt]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem Node.inside_ray {q : Square} (h : Node q) {t : ℝ}
    (hl : -(π/8) < t) (hh : t < π/8) : q.inside (ray r t) := by
  rcases h with ⟨d,⟨ha,hb⟩,hc,hh'⟩ | h | h
  · rw [aligned_inside hh',hc]
    dsimp only [ray]
    obtain ⟨hx,hy,hz⟩ := axial_point t hl hh
    have hd : d ≤ 8/5 := hb.trans facts.2.1.le
    rw [sub_zero,abs_lt]
    exact ⟨⟨by linarith [u_bounds.2.1],by linarith [r_approx.2]⟩,hz⟩
  · exact h.inside_ray le_rfl u_bounds.2.2.le hl hh
  · exact h.inside_ray u_bounds.2.2.le le_rfl hl hh

end
end Twelve.TenArc
