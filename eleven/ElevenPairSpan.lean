module

public import ElevenSpanNear
public import ElevenSpanClip
public import ElevenOrdering

@[expose] public section

/-!
# Two successive outer squares span at least 83 degrees

If the span were shorter, both arcs on the original test circle would
be shorter than 43.25 degrees. The small-center alternative is
eliminated by clipping the other center towards the first square.
Otherwise the two auxiliary arcs on the circle of radius 1.49
would share an interior point of both squares.
-/
namespace ElevenPilot
open Twelve hiding cap
open Twelve.Rigid Real ElevenOuter ElevenOuter.Span
noncomputable section

private theorem center_ray {q : Square} {d : ℝ} (hx : d*cos (beta q.a q.b)=q.a)
    (hy : d*sin (beta q.a q.b)=q.b) : center q = ray d (direction q) := by
  rw [center,show (q.a,q.b) = ray d (beta q.a q.b) by simp only [ray,hx,hy],frame_ray]
  rw [direction,sub_neg_eq_add,add_comm]

private theorem close_small {q o : Square} (hq : Normalized q) (ho : Normalized o)
    (oq : ¬Inner q) (oo : ¬Inner o) (h : ∀ z, q.inside z → ¬o.inside z)
    (hshort : hi o.a o.b - lo o.a o.b < cap)
    (hang : |direction o - direction q| ≤ gapLimit) (ha : q.a ≤ 81/100) : False := by
  obtain ⟨d,hd,hx,hy,he⟩ := radial_center hq.folded (le_of_not_gt oq)
  obtain ⟨D,hD,hx',hy',he'⟩ := radial_center ho.folded (le_of_not_gt oo)
  have hq' := hq.folded.trans ha
  have hc : |cos (beta q.a q.b)| ≤ 81/100 := by
    rw [abs_of_pos (show 0 < cos (beta q.a q.b) from cos_arctan_pos _)]
    exact (le_mul_of_one_le_left (cos_arctan_pos _).le hd).trans (hx.trans_le ha)
  have hs : |sin (beta q.a q.b)| ≤ 81/100 := by
    have h₁ := le_mul_of_one_le_left (abs_nonneg (sin (beta q.a q.b))) hd
    have h₂ : d*|sin (beta q.a q.b)| = |q.b| := by
      simpa only [abs_mul,abs_of_pos (show 0 < d by linarith)] using congrArg abs hy
    exact h₁.trans (h₂.trans_le hq')
  have hd' : d ≤ 115/100 := by
    have h₁ := pow_le_pow_left₀ hq.large.le ha 2
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) hq' 2
    rw [sq_abs] at h₂
    nlinarith only [he,h₁,h₂]
  have hD' : D ≤ 157/100 := by
    nlinarith only [he',radial_limit ho.folded (le_of_not_gt oo) ho.wall hshort]
  obtain ⟨h₁,h₂,h₃⟩ := relative _ _ _ _ hd hd' hD hD' hang hc hs
  refine no_clip h ?_ ?_ h₁ h₂ h₃
  · rw [center_ray hx' hy',frame_ray,hx,show direction o - q.θ =
      beta q.a q.b + (direction o - direction q) by unfold direction; ring]
    rfl
  · rw [center_ray hx' hy',frame_ray,hy,show direction o - q.θ =
      beta q.a q.b + (direction o - direction q) by unfold direction; ring]
    rfl

private theorem secondary_arc {q : Square} (hq : Normalized q) (oq : ¬Inner q)
    (hshort : hi q.a q.b - lo q.a q.b < cap) (ha : 81/100 ≤ q.a) :
    endpoint q - halfSpan < direction q ∧ direction q < startpoint q + halfSpan ∧
    (∀ t : ℝ, endpoint q - halfSpan ≤ t → t ≤ startpoint q + halfSpan →
      q.inside (ray R t)) := by
  obtain ⟨hl,hu⟩ := side_center hq.folded (le_of_not_gt oq) hq.wall hshort
  unfold endpoint direction startpoint
  refine ⟨by linarith,by linarith,?_⟩
  intro t ht ht'
  rw [Square.inside,frame_ray]
  exact secondary hq.folded (le_of_not_gt oq) hq.wall hshort ha _ (by linarith) (by linarith)

theorem outer_pair_span {q o : Square} (hq : Normalized q) (ho : Normalized o)
    (oq : ¬Inner q) (oo : ¬Inner o) (h : ∀ z, q.inside z → ¬o.inside z)
    (d : direction q ≤ direction o) : startpoint q + 83*π/180 ≤ endpoint o := by
  by_contra! hs
  have hb := arc_before hq ho oq oo h d
  have h₁ : hi q.a q.b - lo q.a q.b < cap := by
    have hp := (ordered_arcs ho oo).2.2.1
    unfold startpoint endpoint at hp hb hs
    unfold strongWidth at hp
    unfold cap
    linarith only [hp,hb,hs,pi_pos]
  have h₂ : hi o.a o.b - lo o.a o.b < cap := by
    have hp := (ordered_arcs hq oq).2.2.1
    unfold startpoint endpoint at hp hb hs
    unfold strongWidth at hp
    unfold cap
    linarith only [hp,hb,hs,pi_pos]
  have hang : |direction o-direction q| ≤ gapLimit := by
    have hp := one_sided (x:=q.a) (y:= -q.b) (by rw [abs_neg]; exact hq.folded)
      (by rw [neg_sq]; exact le_of_not_gt oq) (by rw [abs_neg]; exact hq.wall)
    rw [beta_neg] at hp
    have ht := one_sided ho.folded (le_of_not_gt oo) ho.wall
    rw [abs_of_nonneg (sub_nonneg.mpr d)]
    unfold startpoint endpoint lo at hs
    unfold direction gapLimit
    linarith only [hs,hp,ht]
  have hx : 81/100 ≤ q.a := le_of_not_gt fun e => close_small hq ho oq oo h h₂ hang e.le
  have hy : 81/100 ≤ o.a := le_of_not_gt fun e => close_small ho hq oo oq
    (fun z ho hq => h z hq ho) h₁ (by rwa [abs_sub_comm]) e.le
  obtain ⟨hl,hu,hq'⟩ := secondary_arc hq oq h₁ hx
  obtain ⟨hl',hu',ho'⟩ := secondary_arc ho oo h₂ hy
  have ha : endpoint o - halfSpan ≤ startpoint q + halfSpan := by unfold halfSpan; linarith
  let t := max (endpoint q-halfSpan) (endpoint o-halfSpan)
  exact h _ (hq' t (le_max_left _ _) (max_le (hl.trans hu).le ha))
    (ho' t (le_max_right _ _) (max_le (hl.le.trans (d.trans hu'.le)) (hl'.trans hu').le))

end
end ElevenPilot
