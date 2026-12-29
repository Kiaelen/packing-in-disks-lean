module
public import PulseLaw
public import BadgeThreshold
@[expose] public section

/-!
## Geometry of the terminal pivot as seen from the exceptional square

Reflect the six-term chain, making the exceptional square its first
anchor. The anchor has coordinates (X,−Y), the pivot (p,r), and the
relative orientation is −v. We retain the order of the two center
angles and their full separating-axis disjunction.
-/
namespace ElevenPilot.Badge.Pulse
open Real Twelve Pressure ElevenOuter
noncomputable section
set_option maxHeartbeats 1800000

def H (v : ℝ) := (1+cos v+|sin v|)/2
def D (p r v : ℝ) := p*cos v+r*sin v
def J (p r v : ℝ) := p*sin v-r*cos v

structure View (X Y p r v : ℝ) : Prop where
  x : 1/2 < X
  y : -(1/5) ≤ Y
  hi : X ≤ 65701/100000
  top : X+Y ≤ 3/4
  folded : |r| ≤ p
  outer : 1 ≤ p^2+r^2
  far : (p+1/2)^2+(|r|+1/2)^2 ≤ StarterPanel.R^2
  order : v ≤ beta X Y + beta p r
  sat : (1+|cos v|+|sin v|)/2 ≤ |D p r v-X| ∨
        (1+|cos v|+|sin v|)/2 ≤ |Y-J p r v| ∨
        (1+|cos v|+|sin v|)/2 ≤ |p-D X Y v| ∨
        (1+|cos v|+|sin v|)/2 ≤ |r-J X Y v|

theorem view {q t u : Square} {b c : Bool} (h : Ridge q t u b c) :
    View q.a q.b (pivot h).a (pivot h).b (-theta h) := by
  have hn : Normalized (pivot h) := h.leftPath.reflect.norm 0
  have hw : (pivot h).far ≤ StarterPanel.R^2 := h.leftPath.reflect.far 0
  have hd : direction (mirror (jump q 1)) ≤ direction (pivot h) :=
    (h.leftPath.reflect.range 0).1
  have hs : ∀ z, (mirror (jump q 1)).inside z → ¬(pivot h).inside z :=
    h.leftPath.reflect.before 0
  have ho : ¬Inner (pivot h) := h.leftPath.reflect.outer 0
  refine ⟨h.above_half,h.axial.y,h.axial.hi,?_,hn.folded,le_of_not_gt ho,?_,?_,?_⟩
  · rcases le_total (9/100) q.b with hh|hh
    · exact (h.low_sum hh).le
    · linarith only [hh,h.axial.hi]
  · unfold Square.far at hw
    rwa [abs_of_nonneg ((abs_nonneg _).trans hn.folded)] at hw
  · simp only [direction,mirror,jump,Int.cast_one,one_mul,beta_neg] at hd
    unfold theta
    linarith only [hd]
  · have hp := Three.sat hs
    dsimp only at hp
    rw [show (pivot h).θ-(mirror (jump q 1)).θ=theta h by
      simp only [mirror,jump,Int.cast_one,one_mul,theta];ring] at hp
    simp only [mirror,jump,D,J,cos_neg,sin_neg,abs_neg,le_abs] at hp ⊢
    rcases hp with (hp|hp)|(hp|hp)|(hp|hp)|(hp|hp)
    · exact .inl (.inl (by linarith only [hp]))
    · exact .inl (.inr (by linarith only [hp]))
    · exact .inr (.inl (.inl (by linarith only [hp])))
    · exact .inr (.inl (.inr (by linarith only [hp])))
    · exact .inr (.inr (.inl (.inl (by linarith only [hp]))))
    · exact .inr (.inr (.inl (.inr (by linarith only [hp]))))
    · exact .inr (.inr (.inr (.inl (by linarith only [hp]))))
    · exact .inr (.inr (.inr (.inr (by linarith only [hp]))))

theorem H_one {v : ℝ} (hc : 0 ≤ cos v) : 1 ≤ H v := by
  have ht := tax_min v
  rw [abs_of_nonneg hc] at ht
  unfold H
  linarith only [ht]

namespace View
variable {X Y p r v : ℝ}

theorem Ytop (h : View X Y p r v) : Y ≤ 1/4 := by linarith only [h.x,h.top]

theorem center_le (h : View X Y p r v) : beta X Y ≤ 1/2 := by
  have hx : 0 < X := by linarith only [h.x]
  have hy : Y/X ≤ 1/2 := (div_le_iff₀ hx).mpr (by linarith only [h.Ytop,h.x])
  exact (arctan_mono hy).trans (arctan_le_self (by norm_num))

theorem angle_le (h : View X Y p r v) : v ≤ 1286/1000 := by
  linarith only [h.order,h.center_le,(beta_bounds h.folded h.outer).2,pi_lt_d20]

theorem ordered (h : View X Y p r v) (hv : -(14/10) ≤ v) :
    X*J p r v ≤ Y*D p r v := by
  have hx : 0 < X := by linarith only [h.x]
  have hc : 0 < cos (beta X Y) := cos_arctan_pos _
  let d := X/cos (beta X Y)
  have hd : 0 < d := div_pos hx hc
  have ax : d*cos (beta X Y) = X := div_mul_cancel₀ _ hc.ne'
  have ay : d*sin (beta X Y) = Y := by
    rw [show d*sin (beta X Y) = X*tan (beta X Y) by
      rw [tan_eq_sin_div_cos];unfold d;ring,beta,tan_arctan,mul_div_cancel₀ _ hx.ne']
  obtain ⟨e,he,ap,ar,_⟩ := radial_center h.folded h.outer
  have hs := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr h.order)
    (by linarith only [hv,h.center_le,(beta_bounds h.folded h.outer).2,pi_gt_d20])
  rw [sin_sub,sin_add,cos_add] at hs
  have m := mul_nonneg (mul_nonneg hd.le (show (0:ℝ) ≤ e by linarith only [he])) hs
  have hs' : (d*cos (beta X Y))*J (e*cos (beta p r)) (e*sin (beta p r)) v ≤
      (d*sin (beta X Y))*D (e*cos (beta p r)) (e*sin (beta p r)) v := by
    unfold D J
    linarith only [m]
  rwa [ax,ay,ap,ar] at hs'

theorem order' (h : View X Y p r v) (hv : -(14/10) ≤ v) :
    p*J X Y v ≤ r*D X Y v := by
  have a := h.ordered hv
  unfold D J at *
  linarith only [a]

theorem sat' (h : View X Y p r v) (hc : 0 ≤ cos v) :
    H v ≤ |D p r v-X| ∨ H v ≤ |Y-J p r v| ∨
      H v ≤ |p-D X Y v| ∨ H v ≤ |r-J X Y v| := by
  simpa only [H,abs_of_nonneg hc] using h.sat

end View
end
end ElevenPilot.Badge.Pulse
