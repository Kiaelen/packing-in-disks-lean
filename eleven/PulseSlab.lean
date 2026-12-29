module
public import PulseCharge
@[expose] public section

/-!
## The strip around a radial pivot

Inside this strip a separating axis must be a horizontal axis
of one of the two squares. The angle of that axis stays close
enough to zero to use a cubic envelope.
-/
namespace ElevenPilot.Badge.Pulse
open Real Twelve Pressure ElevenOuter
noncomputable section
set_option maxHeartbeats 2200000

structure Slab (p r P ρ : ℝ) : Prop where
  pl : 151/100 ≤ p
  pu : p ≤ 1658/1000
  rl : -(3/10) ≤ r
  ru : r ≤ 8/100
  radius : p ≤ P
  reach : r ≤ 0 ∨ p^2+r^2 ≤ P^2
  limit : P ≤ 1662/1000
  min : -(1/5) ≤ ρ
  max : ρ ≤ 6/100
  slope : r ≤ ρ*p

structure Near (X Y p r v P ρ : ℝ) : Prop extends View X Y p r v where
  slab : Slab p r P ρ
  lo : -(535/1000) ≤ v

variable {X Y p r v P ρ : ℝ}

theorem Slab.bearing (h : Slab p r P ρ) : beta p r ≤ ρ+4/1000 := by
  have hp : 0 < p := by linarith only [h.pl]
  have hh : beta p r ≤ arctan ρ := arctan_mono ((div_le_iff₀ hp).mpr h.slope)
  rcases le_total 0 ρ with hr|hr
  · linarith only [hh,arctan_le_self hr]
  have hu : -ρ ≤ 1/5 := by linarith only [h.min]
  have hn := neg_nonneg.mpr hr
  have hv := arctan_nonneg.mpr hn
  have ht := arctan_le_self hn
  have hc : 98/100 ≤ cos (arctan (-ρ)) := by
    linarith only [one_sub_sq_div_two_le_cos (x:=arctan (-ρ)),pow_le_pow_left₀ hv (ht.trans hu) 2]
  have hs : sin (arctan (-ρ)) = -ρ*cos (arctan (-ρ)) := by
    rw [←div_eq_iff (cos_arctan_pos _).ne',←tan_eq_sin_div_cos,tan_arctan]
  have hd := mul_le_mul_of_nonneg_left hc hn
  have he := sin_le hv
  rw [arctan_neg] at hd hs he
  linarith only [hh,hu,hd,hs,he]

namespace Near

theorem limit (h : Near X Y p r v P ρ) : v ≤ 504/1000+ρ := by
  linarith only [h.order,h.center_le,h.slab.bearing]

theorem hi' (h : Near X Y p r v P ρ) : v ≤ 564/1000 := by
  linarith only [h.limit,h.slab.max]

theorem highY (h : Near X Y p r v P ρ) (hv : 245/1000+ρ ≤ v) : 12/100 ≤ Y := by
  by_contra! hy
  have hx : 0 < X := by linarith only [h.x]
  have hy' : Y/X ≤ 24/100 := (div_le_iff₀ hx).mpr (by linarith only [hy,h.x])
  have ht : beta X Y ≤ 24/100 :=
    (arctan_mono hy').trans (arctan_le_self (by norm_num))
  linarith only [hv,ht,h.order,h.slab.bearing]

theorem cosine (h : Near X Y p r v P ρ) : 84/100 ≤ cos v := by
  have hu : |v| ≤ 564/1000 := abs_le.mpr ⟨by linarith only [h.lo],h.hi'⟩
  have hh := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hh
  linarith only [hh,one_sub_sq_div_two_le_cos (x:=v)]

theorem sine (h : Near X Y p r v P ρ) : -(516/1000) ≤ sin v ∧ sin v ≤ 564/1000 := by
  constructor
  · rcases le_total 0 v with hv|hv
    · linarith only [sin_nonneg_of_nonneg_of_le_pi hv (by linarith only [h.hi',pi_gt_d20])]
    have hc : 8568/10000 ≤ cos v := by
      linarith only [one_sub_sq_div_two_le_cos (x:=v),
        pow_le_pow_left₀ (neg_nonneg.mpr hv) (show -v ≤ 535/1000 by linarith only [h.lo]) 2]
    by_contra! hs
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8568/10000) hc 2,
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 516/1000)
        (show 516/1000 ≤ -sin v by linarith only [hs]) 2,sin_sq_add_cos_sq v]
  · have ht := le_trans (le_abs_self (sin v)) (show |sin v| ≤ |v| from abs_sin_le_abs)
    exact ht.trans (abs_le.mpr ⟨by linarith only [h.lo],h.hi'⟩)

theorem ordered' (h : Near X Y p r v P ρ) : X*J p r v ≤ Y*D p r v :=
  h.ordered (by linarith only [h.lo])

theorem across (h : Near X Y p r v P ρ) : p*J X Y v ≤ r*D X Y v :=
  h.order' (by linarith only [h.lo])

private theorem prod_abs {x t c d : ℝ} (hx : |x| ≤ c) (ht : |t| ≤ d) :
    -c*d ≤ x*t ∧ x*t ≤ c*d := by
  have h := mul_le_mul hx ht (abs_nonneg _) ((abs_nonneg _).trans hx)
  rw [←abs_mul,abs_le] at h
  rw [neg_mul];exact h

theorem forward (h : Near X Y p r v P ρ) : 1 ≤ D p r v ∧ D p r v ≤ 19/10 := by
  have hc : 0 ≤ cos v := by linarith only [h.cosine]
  have hr := prod_abs (abs_le.mpr (show -(3/10) ≤ r ∧ r ≤ 3/10
    from ⟨h.slab.rl,by linarith only [h.slab.ru]⟩))
    (abs_le.mpr (show -(564/1000) ≤ sin v ∧ sin v ≤ 564/1000
      from ⟨by linarith only [h.sine.1],h.sine.2⟩))
  unfold D
  constructor
  · linarith only [hr.1,h.cosine,mul_le_mul_of_nonneg_right h.slab.pl hc]
  · linarith only [hr.2,cos_le_one v,mul_le_mul_of_nonneg_right h.slab.pu hc]

theorem anchor (h : Near X Y p r v P ρ) :
    (0 ≤ D X Y v ∧ D X Y v ≤ 9/10) ∧ |J X Y v| ≤ 65/100 := by
  have hc := abs_le.mpr (show -(1:ℝ) ≤ cos v ∧ cos v ≤ 1 from ⟨neg_one_le_cos _,cos_le_one _⟩)
  have hx : |X| ≤ 658/1000 := abs_le.mpr ⟨by linarith only [h.x],by linarith only [h.hi]⟩
  have hy : |Y| ≤ 1/4 := abs_le.mpr ⟨by linarith only [h.y],h.Ytop⟩
  have hs : |sin v| ≤ 564/1000 := abs_le.mpr ⟨by linarith only [h.sine.1],h.sine.2⟩
  have hd : 0 ≤ cos v := by linarith only [h.cosine]
  unfold D J
  refine ⟨⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [h.cosine,mul_le_mul_of_nonneg_right h.x.le hd,prod_abs hy hs]
  · linarith only [prod_abs hx hc,prod_abs hy hs]
  · linarith only [prod_abs hx hs,prod_abs hy hc]
  · linarith only [prod_abs hx hs,prod_abs hy hc]

private theorem lateral (h : Near X Y p r v P ρ) : |Y-J p r v| < H v := by
  have hc : 0 ≤ cos v := by linarith only [h.cosine]
  have hh := H_one hc
  have hp := h.ordered'
  obtain ⟨hd,hu⟩ := h.forward
  apply abs_lt.mpr
  constructor
  · by_contra! bad
    have hj : 0 ≤ J p r v := by linarith only [bad,hh,h.y]
    have hy : 0 ≤ Y := by
      by_contra! hY
      linarith only [hp,mul_nonneg (show 0 ≤ X by linarith only [h.x]) hj,
        mul_neg_of_neg_of_pos hY (show 0 < D p r v by linarith only [hd])]
    linarith only [bad,hp,hh,hy,mul_le_mul_of_nonneg_right h.x.le hj,
      mul_le_mul_of_nonneg_left hu hy,h.Ytop]
  · have hs := h.sine.1
    have hj : -(1158/1000)*(516/1000) ≤ (p-1/2)*sin v := by
      linarith only [mul_nonneg (show 0 ≤ p-1/2 by linarith only [h.slab.pl])
        (show 0 ≤ sin v+516/1000 by linarith only [hs]),h.slab.pu]
    unfold H J
    linarith only [h.Ytop,hj,h.cosine,mul_le_mul_of_nonneg_right h.slab.ru hc,neg_le_abs (sin v)]

theorem horizontal (h : Near X Y p r v P ρ) :
    X ≤ D p r v-H v ∨ D X Y v ≤ p-H v := by
  have hc : 0 ≤ cos v := by linarith only [h.cosine]
  have hh := H_one hc
  rcases h.sat' hc with a|a|a|a
  · left;rcases le_abs.mp a with a|a <;>linarith only [hh,a,h.forward.1,h.hi]
  · exact ((not_lt_of_ge a) h.lateral).elim
  · right;rcases le_abs.mp a with a|a <;>linarith only [hh,a,h.anchor.1.2,h.slab.pl]
  · rcases le_abs.mp a with a|a <;>
      linarith only [hh,a,abs_le.mp h.anchor.2,h.slab.rl,h.slab.ru]

end Near
end
end ElevenPilot.Badge.Pulse
