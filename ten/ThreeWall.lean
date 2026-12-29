module

public import TenMarker
public import TenSupport

@[expose] public section

/-!
# A necessary condition for separating an inner and outer square

Project the endpoints of an outer marker onto the separating direction.
For high separating lines we also have the stronger wall inequality.
-/
namespace Twelve.Three
open Real TenArc
noncomputable section

def Height (q : Square) (α : ℝ) : ℝ :=
  q.a*cos α + q.b*sin α + (|cos α|+|sin α|)/2

def Below (h d : ℝ) : Prop :=
  h ≤ 106156/100000 ∧ h ≤ r * cos (d+π/8) ∧
  (896/1000 ≤ h → (h+1)^2 ≤ 2793/1000 + (r * cos (d+π/8))^2)

private theorem projectionBound (x y u v : ℝ)
    (hw : (|x| + 1/2)^2 + (|y| + 1/2)^2 ≤ 9/2)
    (hu : u^2+v^2 = 1) : x*u + y*v - (|u|+|v|)/2 ≤ 106156/100000 := by
  have hu' : |u| ≤ 1 := by nlinarith [sq_abs u, sq_nonneg v]
  have hv' : |v| ≤ 1 := by nlinarith [sq_abs v, sq_nonneg u]
  have h1 : 1 ≤ |u| + |v| := by
    nlinarith [abs_nonneg u,abs_nonneg v,sq_abs u,sq_abs v,mul_nonneg (abs_nonneg u) (abs_nonneg v)]
  have h2 : x*u ≤ |x| := by
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hu')
  have h3 : y*v ≤ |y| := by
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hv')
  have h4 : (x*u+y*v)^2+(x*v-y*u)^2 = x^2+y^2 := by
    linear_combination (x^2+y^2)*hu
  have h5 : (x*u+y*v)^2+(x*u+y*v) ≤ 4 := by
    linarith only [hw,h2,h3,h4,sq_nonneg (x*v-y*u),sq_abs x,sq_abs y]
  have h6 : x*u+y*v ≤ 156156/100000 := by
    by_contra! hn
    nlinarith only [hn,h5]
  linarith only [h1,h6]

private theorem projected (u x a : ℝ) (ha : |a-x| ≤ 1/2) : u*x - |u|/2 ≤ u*a := by
  have h := le_abs_self (u*(x-a))
  rw [abs_mul,abs_sub_comm] at h
  linarith only [h, mul_le_mul_of_nonneg_left ha (abs_nonneg u)]

private theorem projection (o : Square) (β h t z : ℝ) (ho : o.far ≤ 9/2)
    (hm : Marks o t) (hw : h ≤ o.a*cos (β-o.θ)+o.b*sin (β-o.θ) -
      (|cos (β-o.θ)|+|sin (β-o.θ)|)/2) (hz : |z-t| ≤ π/8) :
    h ≤ r * cos (z-β) ∧
    (896/1000 ≤ h → (h+1)^2 ≤ 2793/1000 + (r * cos (z-β))^2) := by
  have hc := mark_closed hm z hz
  rw [Square.closed,frame_ray] at hc
  let u := cos (β-o.θ)
  let v := sin (β-o.θ)
  let a := r*cos (z-o.θ)
  let b := r*sin (z-o.θ)
  change |a-o.a| ≤ 1/2 ∧ |b-o.b| ≤ 1/2 at hc
  change h ≤ o.a*u+o.b*v-(|u|+|v|)/2 at hw
  have h0 : u^2 + v^2 = 1 := by unfold u v; linarith only [sin_sq_add_cos_sq (β-o.θ)]
  have hr : a^2 + b^2 = 1+√2/2 := by
    change a^2 + b^2 = 1+Ten.u
    rw [←r_sq]
    unfold a b
    linear_combination r^2 * sin_sq_add_cos_sq (z-o.θ)
  have hs : r * cos (z-β) = u*a + v*b := by
    rw [show z-β = (z-o.θ)-(β-o.θ) by ring,cos_sub]
    unfold u v a b
    ring
  rw [hs]
  refine ⟨?_,fun hi => wallSupport _ _ _ _ _ _ ho h0 hc.1 hc.2 hr h hi ?_⟩
  · linarith only [hw, projected u o.a a hc.1, projected v o.b b hc.2]
  · linarith only [hw]

private theorem back (z : ℝ) (hl : 5*π/8 ≤ z) (hu : z ≤ 11*π/8) :
    r * cos z ≤ -(1:ℝ)/2 := by
  have h := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (π-z))
    (show 3*π/8 ≤ π by linarith [pi_pos])
    (show |π-z| ≤ 3*π/8 by rw [abs_le]; constructor <;> linarith)
  rw [cos_abs,cos_pi_sub,show 3*π/8 = π/2-π/8 by ring,cos_pi_div_two_sub] at h
  linarith only [mul_le_mul_of_nonneg_left h r_pos.le,circle_endpoints.1]

theorem below_of_wall (q o : Square) (α t : ℝ) (ho : o.far ≤ 9/2) (hm : Marks o t)
    (hr : -π/4 ≤ t-q.θ ∧ t-q.θ ≤ 3*π/4) (ha : -3*π/4 ≤ α ∧ α ≤ 5*π/4)
    (hl : -(49:ℝ)/100 ≤ Height q α)
    (hw : Height q α ≤ o.a*cos (q.θ+α-o.θ)+o.b*sin (q.θ+α-o.θ) -
      (|cos (q.θ+α-o.θ)|+|sin (q.θ+α-o.θ)|)/2) :
    |t-q.θ-α| ≤ π/2 ∧ ∀ d : ℝ, 0 ≤ d → d ≤ |t-q.θ-α| → Below (Height q α) d := by
  have hmax := hw.trans (projectionBound o.a o.b _ _ ho
    (by linarith only [sin_sq_add_cos_sq (q.θ+α-o.θ)]))
  have hyp (x : ℝ) (hx : |x| ≤ π/8) :
      Height q α ≤ r*cos (|t-q.θ-α|+x) ∧
      (896/1000 ≤ Height q α → (Height q α+1)^2 ≤ 2793/1000+(r*cos (|t-q.θ-α|+x))^2) := by
    rcases le_total 0 (t-q.θ-α) with h | h
    · rw [abs_of_nonneg h,show t-q.θ-α+x = t+x-(q.θ+α) by ring]
      exact projection o (q.θ+α) _ _ _ ho hm hw (by rwa [show t+x-t = x by ring])
    · rw [abs_of_nonpos h,show -(t-q.θ-α)+x = -(t-x-(q.θ+α)) by ring,cos_neg]
      exact projection o (q.θ+α) _ _ _ ho hm hw (by rwa [show t-x-t = -x by ring,abs_neg])
  have hp := hyp (π/8) (by rw [abs_of_nonneg (by positivity)])
  have hu : |t-q.θ-α| ≤ 3*π/2 := by
    rw [abs_le]
    constructor <;> linarith only [hr.1,hr.2,ha.1,ha.2]
  have hw' : |t-q.θ-α| ≤ π/2 := by
    by_contra! hn
    rcases le_total |t-q.θ-α| π with hs | hs
    · linarith only [hl,hp.1,back (|t-q.θ-α|+π/8) (by linarith) (by linarith [pi_pos])]
    · have hn' := hyp (-(π/8)) (by rw [abs_neg,abs_of_nonneg (by positivity)])
      linarith only [hl,hn'.1,back (|t-q.θ-α|+ -(π/8)) (by linarith [pi_pos]) (by linarith)]
  refine ⟨hw',fun d hd hd' => ?_⟩
  have he := mul_le_mul_of_nonneg_left
    (cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ d+π/8 by positivity)
      (show |t-q.θ-α|+π/8 ≤ π by linarith [pi_pos]) (by linarith only [hd'])) r_pos.le
  refine ⟨hmax,hp.1.trans he, fun hh => (hp.2 hh).trans ?_⟩
  exact add_le_add_right (pow_le_pow_left₀ (by linarith only [hh,hp.1]) he 2) _

end
end Twelve.Three
