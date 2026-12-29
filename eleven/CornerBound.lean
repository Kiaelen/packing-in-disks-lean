module
public import ElevenOuterGap

@[expose] public section
namespace ElevenPilot
open Twelve Real ElevenOuter _root_.ElevenPilot.Sep
noncomputable section
set_option maxHeartbeats 2000000

def Majorant (A B : ℝ) : Prop :=
  ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u^2+v^2=1 →
    ((1107/500)^2-1/2+(155/100)^2)*u <
      (1/2+A*u-B*v)*(2*(155/100)+u+v)

def highSide (q : Square) (a : ℝ) : ℝ :=
  q.a*cos a+q.b*sin a+tax a/2

theorem point_lower {q : Square} {X Y : ℝ} (n : ℝ)
    (h1 : q.a-1/2 ≤ X) (h2 : X ≤ q.a+1/2) (h3 : q.b-1/2 ≤ Y) (h4 : Y ≤ q.b+1/2) :
    X*cos n+Y*sin n ≤ highSide q n := by
  have hx : |X-q.a| ≤ 1/2 := by rw [abs_le]; constructor <;> linarith only [h1,h2]
  have hy : |Y-q.b| ≤ 1/2 := by rw [abs_le]; constructor <;> linarith only [h3,h4]
  have u := mul_le_mul_of_nonneg_right hx (abs_nonneg (cos n))
  have v := mul_le_mul_of_nonneg_right hy (abs_nonneg (sin n))
  rw [← abs_mul,abs_le] at u v
  unfold highSide tax
  linarith only [u,v]

private theorem upper_transfer (u v e w d t B : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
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


/-- Express the support bound simultaneously in the radial and tilted charts. -/
theorem separator_constraints {q o : Square} (ho : Normalized o)
    (iq : Inner q) (oo : ¬Inner o) (sep : ∀ z, q.inside z → ¬o.inside z)
    {A B : ℝ} (major : Majorant A B) :
    ∃ n : ℝ, 0 < cos (direction o-q.θ-n) ∧
      highSide q n < 1157/1000*cos (direction o-q.θ-n) ∧
      highSide q n < A*cos (direction o-q.θ-n) - B*|sin (direction o-q.θ-n)| := by
  obtain ⟨n,_,hs⟩ := Twelve.Three.normal sep
  let b := beta o.a o.b
  let t := q.θ+n-o.θ
  obtain ⟨d,hd,hx,hy,he⟩ := radial_center ho.folded (le_of_not_gt oo)
  have h₁ : d*|cos b|=o.a := by rw [abs_of_pos (show 0 < cos b from cos_arctan_pos _)]; exact hx
  have h₂ : d*|sin b|=|o.b| := by rw [←hy,abs_mul,abs_of_nonneg (by linarith : 0 ≤ d)]
  have hw : d^2+d*tax b+1/2 ≤ (1107/500)^2 := by
    unfold tax
    linarith only [ho.wall,h₁,h₂,he,sq_abs o.b]
  have hp : d*cos (b-t) = o.a*cos t+o.b*sin t := by
    rw [cos_sub]
    unfold b
    linear_combination cos t * hx + sin t * hy
  have hq : -1/2 < highSide q n := by
    unfold Inner d2 at iq
    have norm : (q.a*cos n+q.b*sin n)^2+(q.a*sin n-q.b*cos n)^2 = q.a^2+q.b^2 := by
      linear_combination (q.a^2+q.b^2)*sin_sq_add_cos_sq n
    have h0 : -1 < q.a*cos n+q.b*sin n := by
      nlinarith only [iq,norm,sq_nonneg (q.a*sin n-q.b*cos n)]
    unfold highSide
    linarith only [tax_min n,h0]
  change highSide q n ≤ o.a*cos t+o.b*sin t-tax t/2 at hs
  rw [← hp] at hs
  have ht := tax_min t
  have hu : 0 < cos (b-t) := by
    by_contra! h
    linarith only [hq,ht,hs,mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ d) h]
  refine ⟨n,?_⟩
  rw [show direction o-q.θ-n=b-t by unfold direction b t; ring]
  refine ⟨hu,?_,?_⟩
  · have hd' : d < 1657/1000 := by
      nlinarith only [hd,hw,mul_le_mul_of_nonneg_left (tax_min b) (show 0 ≤ d by linarith)]
    linarith only [mul_lt_mul_of_pos_right hd' hu,hs,ht,cos_le_one (b-t)]
  · have h0 : cos (b-t)^2+|sin (b-t)|^2=1 := by rw [sq_abs,add_comm,sin_sq_add_cos_sq]
    have h1 := tax_sub b t
    unfold tax at h1
    rw [abs_of_pos hu] at h1
    have h2 := upper_transfer _ _ _ _ _ _ _ hu.le (abs_nonneg _) h0 (tax_min b)
      ht h1 hd hw le_rfl (major _ _ hu.le (abs_nonneg _) h0)
    linarith only [hs,h2]

end
end ElevenPilot
