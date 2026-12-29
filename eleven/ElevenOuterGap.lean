module

public import ElevenSeparation

@[expose] public section

/-!
# An analytic lower bound on the angle between outer centers

The two signed projections onto a separating line's inward normals
are paired using the half-angle identity. Their tangential projections
are taken in absolute value, so the argument also covers centers on
opposite sides of the normal axis. It gives 37.444 degrees with no
search over pairs of squares.
-/
namespace ElevenPilot
open Twelve Real
noncomputable section
namespace Sep

theorem half_angle (u v x y : ℝ) (h : u^2+v^2=1) (h' : x^2+y^2=1) :
    (1+(v*y-u*x))*(u+x)^2 = (1-(v*y-u*x))*(v+y)^2 := by
  linear_combination (v*y-u*x+2*y^2-1)*h + (v*y-u*x+1-2*u^2)*h'

theorem support_sum (u v x y : ℝ) (hv : 0 ≤ v) (hy : 0 ≤ y)
    (h : u^2+v^2=1) (h' : x^2+y^2=1) (he : 793947/1000000 ≤ v*y-u*x) :
    13297/10000*(u+x) ≤ 45065/100000*(v+y) ∧
    115/100*(u+x) ≤ 39/100*(v+y) := by
  have hs := add_nonneg hv hy
  have hh := half_angle u v x y h h'
  have hm : (1+793947/1000000)*(u+x)^2 ≤ (1-793947/1000000)*(v+y)^2 := by
    linarith only [hh,mul_le_mul_of_nonneg_right he (sq_nonneg (u+x)),
      mul_le_mul_of_nonneg_right he (sq_nonneg (v+y))]
  constructor
  · by_contra! hn
    have hk := (sq_lt_sq₀ (by positivity) (by linarith only [hs,hn])).mpr hn
    linarith only [hm,hk,sq_nonneg (v+y)]
  · by_contra! hn
    have hk := (sq_lt_sq₀ (by positivity) (by linarith only [hs,hn])).mpr hn
    linarith only [hm,hk,sq_nonneg (v+y)]

theorem incompatible {u v x y p z : ℝ} (hv : 0 ≤ v) (hy : 0 ≤ y)
    (h : u^2+v^2=1) (h' : x^2+y^2=1) (hp : Profile u v p)
    (hz : Profile x y z) (hs : 1 ≤ p+z) : v*y-u*x < 793947/1000000 := by
  by_contra! he
  obtain ⟨h₁,h₂⟩ := support_sum _ _ _ _ hv hy h h' he
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 x with hx | hx
  · linarith only [hp.1 hu,hz.1 hx,h₁,hs]
  · linarith only [hp.2.1 hu,hz.2.2 hx,h₂,hs]
  · linarith only [hp.2.2 hu,hz.2.1 hx,h₂,hs]
  · linarith only [hp.2.2 hu,hz.2.2 hx,h₂,hs]

theorem normal_depth {q o : Square} (h : ∀ z, q.inside z → ¬o.inside z) :
    ∃ α : ℝ, 1 ≤ depth q (α+π) + depth o α := by
  obtain ⟨t,_,ht⟩ := Twelve.Three.normal h
  refine ⟨q.θ+t,?_⟩
  rw [depth,depth,show q.θ+t+π-q.θ = t+π by ring,tax,tax,
    cos_add_pi,sin_add_pi,abs_neg,abs_neg]
  linarith only [ht]

end Sep

theorem outer_gap_cos {q o : Square} (hq : Normalized q) (ho : Normalized o)
    (oq : ¬Inner q) (oo : ¬Inner o) (h : ∀ z, q.inside z → ¬o.inside z) :
    cos (direction o-direction q) < 793947/1000000 := by
  obtain ⟨α,hs⟩ := Sep.normal_depth h
  let a := direction q - (α+π)
  let b := direction o - α
  have hh := Sep.incompatible (u:=cos a) (v:=|sin a|) (x:=cos b) (y:=|sin b|)
    (abs_nonneg _) (abs_nonneg _) (by rw [sq_abs,add_comm,sin_sq_add_cos_sq])
    (by rw [sq_abs,add_comm,sin_sq_add_cos_sq])
    (Sep.projection hq oq (α+π)) (Sep.projection ho oo α) hs
  rw [show direction o-direction q = (b-a)-π by unfold a b; ring,
    cos_sub_pi,cos_sub]
  have he := neg_le_abs (sin a * sin b)
  rw [abs_mul] at he
  linarith only [he,hh]

theorem outer_gap_strong {q o : Square} (hq : Normalized q) (ho : Normalized o)
    (oq : ¬Inner q) (oo : ¬Inner o) (h : ∀ z, q.inside z → ¬o.inside z)
    (d : direction q ≤ direction o) :
    direction q + 37444*π/(1000*180) < direction o := by
  have hf : 793947/1000000 ≤ cos (37444*π/(1000*180)) := by
    have e := Twelve.DiskTrig.check_sound 90000 100000000 37444 79394796
      (by decide) (by decide) (by decide) (by decide +kernel)
    push_cast at e
    rw [show 37444*π/(1000*180) = 37444*(π/(2*90000)) by ring]
    linarith only [(abs_le.mp e).1]
  by_contra! hn
  have ht := cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr d)
    (show 37444*π/(1000*180) ≤ π by linarith [pi_pos]) (by linarith only [hn])
  exact (not_le.mpr (outer_gap_cos hq ho oq oo h)) (hf.trans ht)

theorem outer_gap {q o : Square} (hq : Normalized q) (ho : Normalized o)
    (oq : ¬Inner q) (oo : ¬Inner o) (h : ∀ z, q.inside z → ¬o.inside z)
    (d : direction q ≤ direction o) :
    direction q + 38328*π/(1024*180) ≤ direction o := by
  linarith only [outer_gap_strong hq ho oq oo h d,pi_pos]

end
end ElevenPilot
