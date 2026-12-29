module
public import EndpointDual
public import CornerSupport

@[expose] public section

/-!
# One-dimensional support estimates for an ordered outer neighbour

A separating normal lies within a quarter-turn of the outer center.
If the center angle is known to be in [a,b], any boundary point of
that interval closer to the normal gives a conservative estimate.
-/
namespace ElevenPilot.Chord
open Twelve Real ElevenOuter ElevenPilot.Sep
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def K (t : ℝ) := (1107/500)^2-1/2+t^2
def Profile (h z : ℝ) : Prop :=
  ∀ t : ℝ, 155/100 ≤ t → (h+1/2)*(2*t+cos z+sin z) ≤ K t*cos z

def Dual (h n e : ℝ) : Prop :=
  ∀ l : ℝ, 0≤l → l≤3/2 →
    h+1+l*(1+r*sin (n-e)) ≤ 1107/500*√(1+l^2)

structure Possible (q : Square) (a b n : ℝ) : Prop where
  lo : a-π/2 ≤ n
  hi : n < b+π/2
  flat : highSide q n ≤ 1157/1000
  left : n ≤ a → Profile (highSide q n) (a-n)
  right : b ≤ n → Profile (highSide q n) (n-b)

private theorem transfer (u v e w d t : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u^2+v^2=1) (he : 1 ≤ e) (hw : 1 ≤ w) (hsub : u+v ≤ e*w)
    (hd : 1 ≤ d) (hwall : d^2+d*e+1/2 ≤ (1107/500)^2)
    (ht : 155/100 ≤ t) :
    (d*u - (w-1)/2)*(2*t+u+v) ≤ K t*u := by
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
  have hw' : d*(2*t+e) ≤ K t := by
    unfold K
    linarith only [hwall,sq_nonneg (d-t)]
  linarith only [mul_le_mul_of_nonneg_right hpen hu',mul_le_mul_of_nonneg_right hw' hu,
    mul_le_mul_of_nonneg_left hh (mul_nonneg (by linarith only [hd]) hu)]

private theorem monotone {h x z : ℝ} (h₀ : -1/2<h) (h₁ : h≤1157/1000)
    (hx : x≤π/2) (hz : 0≤z) (hh : Profile h x) (hle : z≤x) : Profile h z := by
  intro t ht
  have hc := cos_le_cos_of_nonneg_of_le_pi hz (by linarith only [hx,pi_pos]) hle
  have hs := sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hz,pi_pos]) hx hle
  have h₃ := hh t ht
  have h₄ := mul_le_mul_of_nonneg_left hs (show 0 ≤ h+1/2 by linarith only [h₀])
  have h₅ := mul_le_mul_of_nonneg_left hc
    (show 0 ≤ K t - (h+1/2) by unfold K; linarith only [h₁,sq_nonneg t])
  linarith only [h₃,h₄,h₅]

private theorem positive (q : Square) (iq : Inner q) (n : ℝ) :
    -1/2 < highSide q n := by
  unfold Inner d2 at iq
  have norm : (q.a*cos n+q.b*sin n)^2+(q.a*sin n-q.b*cos n)^2 = q.a^2+q.b^2 := by
    linear_combination (q.a^2+q.b^2)*sin_sq_add_cos_sq n
  have h₀ : -1 < q.a*cos n+q.b*sin n := by
    nlinarith only [iq,norm,sq_nonneg (q.a*sin n-q.b*cos n)]
  unfold highSide
  linarith only [tax_min n,h₀]

private theorem zone {x : ℝ} (h₁ : -(3*π/2)≤x) (h₂ : x≤3*π/2)
    (hc : 0<cos x) : |x|≤π/2 := by
  rw [abs_le]
  constructor
  · by_contra! hn
    have h := cos_nonneg_of_mem_Icc (show x+π ∈ Set.Icc (-(π/2)) (π/2) by
      constructor <;> linarith)
    rw [cos_add_pi] at h
    linarith only [h,hc]
  · by_contra! hn
    have h := cos_nonneg_of_mem_Icc (show x-π ∈ Set.Icc (-(π/2)) (π/2) by
      constructor <;> linarith)
    rw [cos_sub_pi] at h
    linarith only [h,hc]

theorem possible {q o : Square} (ho : Normalized o) (iq : Inner q) (oo : ¬Inner o)
    (sep : ∀ z, q.inside z → ¬o.inside z) {a b : ℝ}
    (ha : -(π/4) ≤ a) (hb : b ≤ 3*π/4)
    (lo : a ≤ direction o-q.θ) (hi : direction o-q.θ < b) :
    ∃ n, Possible q a b n ∧ ∀ e, endpoint o-q.θ≤e → e-π/2≤n → Dual (highSide q n) n e := by
  obtain ⟨n,⟨nl,nu⟩,hs⟩ := Twelve.Three.normal sep
  let f := beta o.a o.b
  let t := q.θ+n-o.θ
  obtain ⟨d,hd,hx,hy,he⟩ := radial_center ho.folded (le_of_not_gt oo)
  have h₁ : d*|cos f|=o.a := by rw [abs_of_pos (show 0 < cos f from cos_arctan_pos _)]; exact hx
  have h₂ : d*|sin f|=|o.b| := by rw [←hy,abs_mul,abs_of_nonneg (by linarith : 0 ≤ d)]
  have hw : d^2+d*tax f+1/2 ≤ (1107/500)^2 := by
    unfold tax
    linarith only [ho.wall,h₁,h₂,he,sq_abs o.b]
  have hp : d*cos (f-t) = o.a*cos t+o.b*sin t := by
    rw [cos_sub]
    unfold f
    linear_combination cos t * hx + sin t * hy
  have hq := positive q iq n
  change highSide q n ≤ o.a*cos t+o.b*sin t-tax t/2 at hs
  have hs' := hs
  rw [← hp] at hs
  have hu : 0 < cos (f-t) := by
    by_contra! h
    linarith only [hq,tax_min t,hs,mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ d) h]
  have hft : f-t = direction o-q.θ-n := by unfold f t direction; ring
  have hz := zone (by linarith only [hft,ha,lo,nu]) (by linarith only [hft,hi,hb,nl]) hu
  have htz := abs_le.mp hz
  have limit : highSide q n ≤ 1157/1000 := by
    have hd' : d < 1657/1000 := by
      nlinarith only [hd,hw,mul_le_mul_of_nonneg_left (tax_min f) (show 0 ≤ d by linarith)]
    linarith only [hs,tax_min t,hd',
      mul_le_mul_of_nonneg_left (cos_le_one (f-t)) (show 0≤d by linarith only [hd])]
  have pr : Profile (highSide q n) |f-t| := by
    intro s hs₀
    have e₁ : sin |f-t| = |sin (f-t)| := by
      rcases le_total 0 (f-t) with h|h
      · rw [abs_of_nonneg h,abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi h
          (by linarith only [htz,pi_pos]))]
      · rw [abs_of_nonpos h,sin_neg,abs_of_nonpos (sin_nonpos_of_nonpos_of_neg_pi_le h
          (by linarith only [htz,pi_pos]))]
    have h0 : cos (f-t)^2+|sin (f-t)|^2=1 := by rw [sq_abs,cos_sq_add_sin_sq]
    have h1 := tax_sub f t
    unfold tax at h1
    rw [abs_of_pos hu] at h1
    have h2 := transfer _ _ _ _ _ _ hu.le (abs_nonneg _) h0 (tax_min f)
      (tax_min t) h1 hd hw hs₀
    rw [cos_abs,e₁]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ ?_) h2
    · linarith only [hs]
    · linarith only [hs₀,hu,abs_nonneg (sin (f-t))]
  refine ⟨n,⟨by linarith only [htz,hft,lo],by linarith only [htz,hft,hi],limit,?_,?_⟩,?_⟩
  · intro h
    apply monotone hq limit hz (sub_nonneg.mpr h) pr
    linarith only [hft,lo,le_abs_self (f-t)]
  · intro h
    apply monotone hq limit hz (sub_nonneg.mpr h) pr
    linarith only [hft,hi,neg_le_abs (f-t)]
  · intro e he ht l hl hu
    have h₀ := one_sided ho.folded (le_of_not_gt oo) ho.wall
    have h₁ : n-(endpoint o-q.θ) ≤ π/2 := by
      unfold direction at hft
      unfold endpoint
      linarith only [hft,htz,h₀,pi_pos]
    have h₂ := sin_le_sin_of_le_of_le_pi_div_two (show -(π/2) ≤ n-e by linarith only [ht])
      h₁ (by linarith only [he])
    have h₃ := endpoint_dual ho oo (q.θ+n) l hl hu
    rw [show q.θ+n-endpoint o=n-(endpoint o-q.θ) by ring] at h₃
    unfold t at hs'
    linarith only [hs',h₃,mul_le_mul_of_nonneg_left h₂ (mul_nonneg hl r_pos.le)]

end
end ElevenPilot.Chord
