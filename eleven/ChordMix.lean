module
public import ChordEstimate

@[expose] public section

/-!
# Testing two projections at the ends of a short angular interval

The unit vector at an intermediate angle is a nonnegative combination
of the two end vectors, with coefficient sum at least one. A linear
inequality with a nonnegative threshold is checked at both ends. For
the center estimate we also check the mixed quadratic coefficient.
-/
namespace ElevenPilot.Chord
open Twelve Real ElevenOuter ElevenPilot.Sep
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

structure Blend (a n b p q : ℝ) : Prop where
  left : 0≤p
  right : 0≤q
  total : 1≤p+q
  c : cos n=p*cos a+q*cos b
  s : sin n=p*sin a+q*sin b

theorem segment {a n b : ℝ} (ab : a<b) (an : a≤n) (nb : n≤b)
    (ba : b-a<π) : ∃ p q, Blend a n b p q := by
  have h := sin_pos_of_pos_of_lt_pi (sub_pos.mpr ab) ba
  have hu := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr nb) (by linarith only [an,ba])
  have hv := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr an) (by linarith only [nb,ba])
  refine ⟨sin (b-n)/sin (b-a),sin (n-a)/sin (b-a),div_nonneg hu h.le,
    div_nonneg hv h.le,?_,?_,?_⟩
  · rw [←add_div,le_div_iff₀ h,one_mul]
    have e := sin_add (b-n) (n-a)
    rw [sub_add_sub_cancel] at e
    linarith only [e,mul_le_mul_of_nonneg_left (cos_le_one (n-a)) hu,
      mul_le_mul_of_nonneg_right (cos_le_one (b-n)) hv]
  · field_simp
    simp only [sin_sub]
    ring
  · field_simp
    simp only [sin_sub]
    ring

def projection (x y t : ℝ) := x*cos t+y*sin t

variable {a n b p q : ℝ}

theorem Blend.project (h : Blend a n b p q) (x y : ℝ) :
    projection x y n = p*projection x y a + q*projection x y b := by
  unfold projection
  rw [h.c,h.s]
  ring

theorem Blend.rotate (h : Blend a n b p q) (e : ℝ) :
    Blend (a-e) (n-e) (b-e) p q := by
  refine ⟨h.left,h.right,h.total,?_,?_⟩
  · simp only [cos_sub,h.c,h.s];ring
  · simp only [sin_sub,h.c,h.s];ring

theorem Blend.reverse (h : Blend a n b p q) (e : ℝ) :
    Blend (e-a) (e-n) (e-b) p q := by
  refine ⟨h.left,h.right,h.total,?_,?_⟩
  · simp only [cos_sub,h.c,h.s];ring
  · simp only [sin_sub,h.c,h.s];ring

theorem Blend.unit (h : Blend a n b p q) :
    p^2+q^2+2*p*q*cos (b-a)=1 := by
  have e := cos_sq_add_sin_sq n
  rw [h.c,h.s] at e
  rw [cos_sub]
  linear_combination e - p^2 * cos_sq_add_sin_sq a - q^2 * cos_sq_add_sin_sq b

private theorem combine {x y z : ℝ} (h : Blend a n b p q)
    (hz : 0≤z) (hx : z<x) (hy : z<y) : z<p*x+q*y := by
  have hl := mul_le_mul_of_nonneg_left hx.le h.left
  have hr := mul_le_mul_of_nonneg_left hy.le h.right
  have hh := mul_le_mul_of_nonneg_right h.total hz
  rcases lt_or_eq_of_le h.left with hp|hp
  · linarith only [mul_lt_mul_of_pos_left hx hp,hr,hh]
  · have hq : 0<q := by linarith only [hp,h.total]
    linarith only [mul_lt_mul_of_pos_left hy hq,hl,hh]

theorem flat {x y : ℝ} (h : Blend a n b p q)
    (ha : 1157/1000 < projection x y a) (hb : 1157/1000 < projection x y b) :
    1157/1000 < projection x y n := by
  rw [h.project]
  exact combine h (by norm_num) ha hb

theorem dual {x y e l z : ℝ} (h : Blend a n b p q)
    (hl : 0≤l) (hu : l≤3/2) (hz : projection x y n ≤ z) (bad : Dual z n e)
    (ha : 1107/500*√(1+l^2)<projection x y a + 1+l*(1+r*sin (a-e)))
    (hb : 1107/500*√(1+l^2)<projection x y b + 1+l*(1+r*sin (b-e))) : False := by
  let d := 1107/500*√(1+l^2)-1-l
  have hd : 0≤d := by
    unfold d
    by_contra! ht
    have hs := sq_sqrt (show 0≤1+l^2 by positivity)
    nlinarith only [ht,hs,sqrt_nonneg (1+l^2),sq_nonneg (l-1),sq_nonneg l]
  have h₁ : d<projection x y a+l*r*sin (a-e) := by unfold d; linarith only [ha]
  have h₂ : d<projection x y b+l*r*sin (b-e) := by unfold d; linarith only [hb]
  have h₃ := combine h hd h₁ h₂
  have h₄ := bad l hl hu
  rw [(h.rotate e).s] at h₄
  rw [h.project] at hz
  unfold d at h₃
  linarith only [h₃,h₄,hz]

def linear (t h z : ℝ) := (cos z+sin z)/2-K t*cos z+2*t*h

structure End (t h z d : ℝ) : Prop where
  neg : d≤0
  bound : d≤linear t h z
  pos : 0<h*(cos z+sin z)+t+d

private theorem expand_positive {t l v h g x y k : ℝ}
    (mix : Blend a n b p q) (hl : l≤0) (hv : v≤0)
    (hx : l≤x) (hy : v≤y) (h₁ : 0<h*(cos a+sin a)+t+l)
    (h₂ : 0<g*(cos b+sin b)+t+v)
    (h₃ : 0≤h*(cos b+sin b)+g*(cos a+sin a)+2*t*cos (b-a)+l+v)
    (hk : k=p*x+q*y) :
    0<(p*h+q*g)*(cos n+sin n)+t+k := by
  have e : (p+q)*(p*l+q*v)≤k := by
    have h0 := add_nonpos (mul_nonpos_of_nonneg_of_nonpos mix.left hl)
      (mul_nonpos_of_nonneg_of_nonpos mix.right hv)
    linarith only [hk,mul_le_mul_of_nonpos_right mix.total h0,
      mul_le_mul_of_nonneg_left hx mix.left,mul_le_mul_of_nonneg_left hy mix.right]
  have ep := mul_nonneg (mul_nonneg mix.left mix.right) h₃
  have eq : 0 < p^2*(h*(cos a+sin a)+t+l)+q^2*(g*(cos b+sin b)+t+v) := by
    rcases lt_or_eq_of_le mix.left with hp|hp
    · exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) h₁)
        (mul_nonneg (sq_nonneg _) h₂.le)
    · have hq : 0<q := by linarith only [hp,mix.total]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) h₁.le) (mul_pos (by positivity) h₂)
  rw [mix.c,mix.s]
  linarith only [e,ep,eq,congrArg (fun r => t*r) mix.unit]

theorem profile {t h g v z x y : ℝ} (ht : 155/100≤t)
    (mix : Blend a n b p q) (ha : End t h a x) (hb : End t g b y)
    (hm : 0≤h*(cos b+sin b)+g*(cos a+sin a)+2*t*cos (b-a)+x+y)
    (he : v=p*h+q*g) (hz : v≤z) (hn : 0≤n) (hu : n≤π/2)
    (bad : Profile z n) : False := by
  have h₁ : linear t v n = p*linear t h a + q*linear t g b := by
    unfold linear; rw [mix.c,mix.s,he];ring
  have h₂ := expand_positive mix ha.neg hb.neg ha.bound hb.bound ha.pos hb.pos hm h₁
  rw [←he] at h₂
  unfold linear at h₂
  have hp : 0≤2*t+cos n+sin n := by
    linarith only [ht,cos_nonneg_of_mem_Icc (show n∈Set.Icc (-(π/2)) (π/2) from
      ⟨by linarith only [hn,pi_pos],hu⟩),
      sin_nonneg_of_nonneg_of_le_pi hn (by linarith only [hu,pi_pos])]
  linarith only [h₂,bad t ht,mul_le_mul_of_nonneg_right hz hp]

end
end ElevenPilot.Chord
