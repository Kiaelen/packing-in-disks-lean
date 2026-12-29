module
public import ElevenNormals
public import ElevenOrderData
public import ThreeNormal
@[expose] public section

/-!
## Separators in the lift of the center angles

A line between an earlier and a later outer center has a unique normal
representative in the half-turn starting at the midpoint of the rays.
The proof uses that their radii differ by less than the diameter of an
inscribed disk. Separators from an inner square are lifted relative to
the outer center alone.
-/
namespace ElevenPilot
open Twelve ElevenOuter Real
noncomputable section

def floorHeight (q : Square) (a : ℝ) : ℝ := support q.a q.b (a-q.θ)
def roofHeight (q : Square) (a : ℝ) : ℝ := -floorHeight q (a-π)

theorem roof_eq (q : Square) (a : ℝ) :
    roofHeight q a = q.a*cos (a-q.θ)+q.b*sin (a-q.θ)+(|cos (a-q.θ)|+|sin (a-q.θ)|)/2 := by
  rw [roofHeight,floorHeight,support,sub_right_comm,cos_sub_pi,sin_sub_pi,abs_neg,abs_neg]
  ring

theorem floor_period (q : Square) (a : ℝ) (k : ℤ) :
    floorHeight q (a-k*(2*π)) = floorHeight q a := by
  rw [floorHeight,floorHeight,support,support,sub_right_comm,cos_sub_int_mul_two_pi,sin_sub_int_mul_two_pi]

theorem roof_period (q : Square) (a : ℝ) (k : ℤ) :
    roofHeight q (a-k*(2*π)) = roofHeight q a := by
  rw [roofHeight,roofHeight,sub_right_comm,floor_period]

theorem floor_mirror (q : Square) (a : ℝ) :
    floorHeight (mirror q) (-a) = floorHeight q a := by
  simp only [floorHeight,support,mirror,neg_sub_neg,←neg_sub a,cos_neg,sin_neg,abs_neg]
  ring

/-- A radial representation retaining the full norm bound. -/
theorem normalized_depth {q : Square} (hq : Normalized q) (oq : ¬Inner q) :
    ∃ d : ℝ, 1 ≤ d ∧ d ≤ 1657/1000 ∧
      ∀ a, floorHeight q a + 1/2 ≤ d*cos (a-direction q) := by
  obtain ⟨d,hd,hx,hy,he⟩ := radial_center hq.folded (le_of_not_gt oq)
  have h : d ≤ q.a+|q.b| := by
    nlinarith only [hd,he,sq_abs q.b,mul_nonneg hq.large.le (abs_nonneg q.b),hq.large,abs_nonneg q.b]
  refine ⟨d,hd,?_,fun a => ?_⟩
  · nlinarith only [he,hq.wall,h,sq_abs q.b,hd]
  · rw [direction,←sub_sub]
    exact support_cos _ hx hy

theorem floor_max {q : Square} (hq : Normalized q) (oq : ¬Inner q) (a : ℝ) :
    floorHeight q a ≤ 1157/1000 := by
  obtain ⟨d,hd,hd',hm⟩ := normalized_depth hq oq
  linarith only [hd',hm a,mul_le_of_le_one_right (by linarith : 0 ≤ d) (cos_le_one (a-direction q))]

theorem roof_min {q : Square} (iq : Inner q) (a : ℝ) : -1/2 < roofHeight q a := by
  rw [roof_eq]
  have hs : (q.a*cos (a-q.θ)+q.b*sin (a-q.θ))^2 + (q.a*sin (a-q.θ)-q.b*cos (a-q.θ))^2 = d2 q := by
    unfold d2
    linear_combination (q.a^2+q.b^2)*sin_sq_add_cos_sq (a-q.θ)
  change d2 q < 1 at iq
  nlinarith only [hs,sq_nonneg (q.a*sin (a-q.θ)-q.b*cos (a-q.θ)),iq,tax_min (a-q.θ)]

theorem separator_lift {q o : Square} (h : ∀ p, q.inside p → ¬o.inside p) (c : ℝ) :
    ∃ a : ℝ, c-π ≤ a ∧ a ≤ c+π ∧ roofHeight q a ≤ floorHeight o a := by
  obtain ⟨t,_,ht⟩ := Three.normal h
  obtain ⟨k,⟨hl,hu⟩,_⟩ := existsUnique_sub_zsmul_mem_Ico
    (show 0 < 2*π by positivity) (q.θ+t) (c-π)
  simp only [zsmul_eq_mul] at hl hu
  refine ⟨q.θ+t-k*(2*π),hl,by linarith only [hu],?_⟩
  rw [roof_period,floor_period,roof_eq,add_sub_cancel_left]
  exact ht

/-- A line of height h perpendicular to angle a. -/
structure Divider (q o : Square) (a h : ℝ) : Prop where
  left : roofHeight q a ≤ h
  right : h ≤ floorHeight o a
  height : |h| ≤ 1157/1000
  incoming : |a-direction o| ≤ π
  outgoing : |direction q+π-a| ≤ π

/-- For inner-to-outer edges only the incoming lift is needed. -/
structure Starter (q o : Square) (a h : ℝ) : Prop where
  left : roofHeight q a = h
  right : h ≤ floorHeight o a
  near : -1/2 < h
  far : h ≤ 1157/1000
  incoming : |a-direction o| ≤ π

theorem starter {q o : Square} (iq : Inner q) (ho : Normalized o) (oo : ¬Inner o)
    (h : ∀ p, q.inside p → ¬o.inside p) : ∃ a t, Starter q o a t := by
  obtain ⟨a,hl,hu,hs⟩ := separator_lift h (direction o)
  exact ⟨a,_,rfl,hs,roof_min iq a,hs.trans (floor_max ho oo a),
    abs_le.mpr ⟨by linarith only [hl],by linarith only [hu]⟩⟩

private theorem oriented {x y r s a : ℝ} (hx : 1 ≤ r) (hx' : r ≤ 1657/1000)
    (hy : 1 ≤ s) (hy' : s ≤ 1657/1000) (hxy : x ≤ y) (hyx : y ≤ x+2*π)
    (hl : (x+y)/2-π ≤ a) (hs : 1 ≤ s*cos (a-y) - r*cos (a-x)) :
    (x+y)/2 ≤ a := by
  by_contra! hn
  have hdiff : cos (a-y)-cos (a-x) = 2*sin (a-(x+y)/2)*sin ((y-x)/2) := by
    rw [show a-y = (a-(x+y)/2)-((y-x)/2) by ring,
      show a-x = (a-(x+y)/2)+((y-x)/2) by ring,cos_sub,cos_add]; ring
  have h₁ : sin (a-(x+y)/2) ≤ 0 := by
    have hh := sin_nonneg_of_nonneg_of_le_pi
      (show 0 ≤ -(a-(x+y)/2) by linarith only [hn]) (by linarith only [hl])
    rwa [sin_neg,neg_nonneg] at hh
  have h₂ := sin_nonneg_of_nonneg_of_le_pi
    (show 0 ≤ (y-x)/2 by linarith only [hxy]) (by linarith only [hyx])
  have ht : cos (a-y) ≤ cos (a-x) := by
    linarith only [hdiff,mul_nonpos_of_nonpos_of_nonneg (show 2*sin (a-(x+y)/2) ≤ 0 by linarith) h₂]
  have hb : |(s-r)*cos (a-y)| ≤ 657/1000 := by
    rw [abs_mul]
    have hd : |s-r| ≤ 657/1000 := abs_le.mpr ⟨by linarith only [hx',hy],by linarith only [hx,hy']⟩
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans hd
  linarith only [hs,(abs_le.mp hb).2,mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ r)]

theorem divider {q o : Square} (hq : Normalized q) (oq : ¬Inner q)
    (ho : Normalized o) (oo : ¬Inner o) (h : ∀ p, q.inside p → ¬o.inside p)
    (hqo : direction q ≤ direction o) (hoq : direction o ≤ direction q+2*π) :
    ∃ a t, Divider q o a t := by
  obtain ⟨a,hl,hu,hs⟩ := separator_lift h ((direction q+direction o)/2)
  obtain ⟨r,hx,hx',fx⟩ := normalized_depth hq oq
  obtain ⟨s,hy,hy',fy⟩ := normalized_depth ho oo
  have hh := fx (a-π)
  rw [show a-π-direction q=a-direction q-π by ring,cos_sub_pi] at hh
  have hgap : 1 ≤ s*cos (a-direction o)-r*cos (a-direction q) := by
    unfold roofHeight at hs
    linarith only [hh,hs,fy a]
  have hmid := oriented hx hx' hy hy' hqo hoq hl hgap
  refine ⟨a,_,le_rfl,hs,abs_le.mpr ⟨?_,hs.trans (floor_max ho oo a)⟩,
    abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩
  · rw [roofHeight,neg_le_neg_iff]
    exact floor_max hq oq _
  all_goals linarith only [hu,hmid,hqo,hoq]

end
end ElevenPilot
