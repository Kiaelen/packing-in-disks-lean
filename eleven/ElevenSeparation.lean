module

public import ElevenEndpoints
public import ElevenArcSide
public import ThreeNormal

@[expose] public section

/-!
# Support certificates for two outer squares

Let u be the signed unit projection of the center ray along a normal
pointing *towards* the other square. Let v be the absolute tangential
projection. For positive u there are two convenient affine majorants.
Two completed-square identities verify them on the unit circle. The
estimate for a negative u uses only the lower radial bound.
-/
namespace ElevenPilot.Sep
open Twelve Real ElevenOuter
noncomputable section

def tax (a : ℝ) : ℝ := |cos a|+|sin a|

theorem tax_min (a : ℝ) : 1 ≤ tax a := by
  unfold tax
  nlinarith [sin_sq_add_cos_sq a,sq_abs (cos a),sq_abs (sin a),abs_nonneg (cos a),
    abs_nonneg (sin a),mul_nonneg (abs_nonneg (cos a)) (abs_nonneg (sin a))]

theorem tax_sub (a b : ℝ) : tax (a-b) ≤ tax a * tax b := by
  unfold tax
  rw [cos_sub,sin_sub]
  have hx := abs_add_le (cos a*cos b) (sin a*sin b)
  have hy := abs_sub (sin a*cos b) (cos a*sin b)
  simp only [abs_mul] at hx hy
  linarith only [hx,hy]

/-- The radial tangent plus the support penalty from a rotated
square. The latter covers the entire loss from replacing the local
one-norm by the one-norm in the frame of the separating normal. -/
private theorem transfer (u v e w d t B : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u^2+v^2=1) (he : 1 ≤ e) (hw : 1 ≤ w) (hsub : u+v ≤ e*w)
    (hd : 1 ≤ d) (hwall : d^2+d*e+1/2 ≤ (1107/500)^2)
    (ht : 155/100 ≤ t)
    (hB : ((1107/500)^2-1/2+t^2)*u < B*(2*t+u+v)) :
    d*u - (w-1)/2 < B := by
  have hd' : d ≤ 5/3 := by
    nlinarith only [hwall,hd,mul_le_mul_of_nonneg_left he (show 0 ≤ d by linarith)]
  have huv' : 1 ≤ u+v := by nlinarith only [huv,hu,hv,mul_nonneg hu hv]
  have hmax : u*(u+v) ≤ 121/100 := by
    linarith only [huv,sq_nonneg (21*u-50*v),sq_nonneg v]
  have hu' := sub_nonneg.mpr hw
  have hh : u+v-e ≤ (u+v)*(w-1) := by
    rcases le_total e (u+v) with h|h
    · linarith only [hsub,mul_le_mul_of_nonneg_right h hu']
    · exact (sub_nonpos.mpr h).trans (mul_nonneg (add_nonneg hu hv) hu')
  have hpen : d*u*(u+v) ≤ (2*t+u+v)/2 := by
    have h := mul_le_mul hd' hmax (mul_nonneg hu (add_nonneg hu hv)) (by norm_num)
    linarith only [h,huv',ht]
  have hpen' := mul_le_mul_of_nonneg_right hpen hu'
  have hw' : d*(2*t+e) ≤ (1107/500)^2-1/2+t^2 := by
    linarith only [hwall,sq_nonneg (d-t)]
  apply (mul_lt_mul_iff_left₀ (show 0 < 2*t+u+v by linarith)).mp
  linarith only [hB,hpen',mul_le_mul_of_nonneg_right hw' hu,
    mul_le_mul_of_nonneg_left hh (mul_nonneg (by linarith only [hd]) hu)]

private theorem first (u v : ℝ) (h : u^2+v^2=1) :
    ((1107/500)^2-1/2+(1559/1000)^2)*u <
      (1/2+13297/10000*u-45065/100000*v)*(2*(1559/1000)+u+v) := by
  -- Add 0.779 times the circle identity and complete both squares.
  linarith only [h,
    sq_nonneg (2*(21087/10000)*u+87905/100000*v-21862724/10000000),
    sq_nonneg (199683767750*v-189543859136)]

private theorem second (u v : ℝ) (h : u^2+v^2=1) :
    ((1107/500)^2-1/2+(1574/1000)^2)*u <
      (57/100+115/100*u-39/100*v)*(2*(1574/1000)+u+v) := by
  -- Here the multiplier is 0.503.
  linarith only [h,
    sq_nonneg (2*(1653/1000)*u+760/1000*v-2689072/1000000),
    sq_nonneg (1695560*v-1307276)]

def Profile (u v z : ℝ) : Prop :=
  (0 ≤ u → z < 1/2 + 13297/10000*u - 45065/100000*v) ∧
  (0 ≤ u → z < 57/100 + 115/100*u - 39/100*v) ∧
  (u ≤ 0 → z < 43/100 + 115/100*u - 39/100*v)

theorem profile (u v e w d : ℝ) (hv : 0 ≤ v)
    (huv : u^2+v^2=1) (he : 1 ≤ e) (hw : 1 ≤ w) (hsub : |u|+v ≤ e*w)
    (hd : 1 ≤ d) (hwall : d^2+d*e+1/2 ≤ (1107/500)^2) :
    Profile u v (d*u-(w-1)/2) := by
  refine ⟨fun hu => ?_,fun hu => ?_,fun hu => ?_⟩
  · rw [abs_of_nonneg hu] at hsub
    exact transfer _ _ _ _ _ _ _ hu hv huv he hw hsub hd hwall (by norm_num : (155:ℝ)/100 ≤ 1559/1000)
      (first _ _ huv)
  · rw [abs_of_nonneg hu] at hsub
    exact transfer _ _ _ _ _ _ _ hu hv huv he hw hsub hd hwall (by norm_num : (155:ℝ)/100 ≤ 1574/1000)
      (second _ _ huv)
  · have h : -15*u+39*v < 43 := by
      by_contra! hn
      linarith only [huv,sq_nonneg (39*u+15*v),pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 43) hn 2]
    linarith only [h,mul_le_mul_of_nonpos_right hd hu,hw]

def depth (q : Square) (α : ℝ) : ℝ :=
  q.a*cos (α-q.θ)+q.b*sin (α-q.θ) - (tax (α-q.θ)-1)/2

theorem projection {q : Square} (hq : Normalized q) (oq : ¬Inner q) (α : ℝ) :
    Profile (cos (direction q-α)) |sin (direction q-α)| (depth q α) := by
  let b := beta q.a q.b
  let t := α-q.θ
  obtain ⟨d,hd,hx,hy,he⟩ := radial_center hq.folded (le_of_not_gt oq)
  have h₁ : d*|cos b|=q.a := by rw [abs_of_pos (show 0 < cos b from cos_arctan_pos _)]; exact hx
  have h₂ : d*|sin b|=|q.b| := by rw [←hy,abs_mul,abs_of_nonneg (by linarith : 0 ≤ d)]
  have hw : d^2+d*tax b+1/2 ≤ (1107/500)^2 := by
    unfold tax
    linarith only [hq.wall,h₁,h₂,he,sq_abs q.b]
  have hp : d*cos (b-t) = q.a*cos t+q.b*sin t := by
    rw [cos_sub]
    unfold b
    linear_combination cos t * hx + sin t * hy
  have hi := profile (cos (b-t)) |sin (b-t)| _ _ d (abs_nonneg _)
    (by rw [sq_abs,add_comm,sin_sq_add_cos_sq]) (tax_min b) (tax_min t) (tax_sub b t) hd hw
  rw [hp] at hi
  rw [show direction q-α = b-t by unfold direction b t; ring]
  exact hi

end
end ElevenPilot.Sep
