module
public import PulseEnds
@[expose] public section

/-!
## The first interval of admissible pivot angles

For a deviation w, cap the sum v+w by the smaller of that sum
and the certified length L. This keeps the angular argument on
the short trigonometric interval without assuming w is small.
-/
namespace ElevenPilot.Badge.Pulse
open Real Twelve Pressure
noncomputable section
set_option maxHeartbeats 2600000

variable {X Y p r v P ρ z d V L G e A B f : ℝ}

theorem cost_lower (hr : -(1/5) ≤ ρ) (hz : 0 ≤ z) (hu : z ≤ 71/100)
    (hd : 0 ≤ d) (hv : d ≤ v) (ht : v ≤ 71/100) :
    min (cost P ρ z 0) (cost P ρ z v) ≤ cost P ρ z d := by
  let a := 2*cos z+(1+ρ)*sin z
  let b := (1+ρ)*sin z
  let c := (1-2*P)*(cos z+ρ*sin z)
  have hb : 0 ≤ b := mul_nonneg (by linarith only [hr]) (small_sin hz hu)
  have he (w : ℝ) (hl : 0 ≤ w) (hh : w ≤ v) :
      2*cost P ρ z w = c + (a*cos w+b*sin w) := by
    unfold cost H a b c
    rw [cos_sub,sin_sub,abs_of_nonneg (small_sin hl (hh.trans ht))]
    ring
  let m := min (cost P ρ z 0) (cost P ρ z v)
  have hm : 2*m-c ≤ a*cos d+b*sin d := by
    apply Three.form_lower (l:=0) (u:=v)
      ⟨le_rfl,hd,hv,by linarith only [ht,pi_gt_d20]⟩
    · have h₀ : m ≤ cost P ρ z 0 := min_le_left _ _
      linarith only [h₀,he 0 le_rfl (hd.trans hv)]
    · have h₁ : m ≤ cost P ρ z v := min_le_right _ _
      linarith only [h₁,he v (hd.trans hv) le_rfl]
    · exact .inr hb
  change m ≤ _
  linarith only [hm,he d hd hv]

theorem Ends.small (h : Ends P ρ V L G) (hp : 3/2 ≤ P) (hr : -(1/5) ≤ ρ)
    (hz : 0 ≤ z) (hu : z ≤ L) (hd : 0 ≤ d) (hv : d ≤ V) (hw : d ≤ z) :
    z-rate*cost P ρ z d < G := by
  have hh := cost_lower (P:=P) hr hz (hu.trans h.top) hd
    (le_min hv hw) (show min V z ≤ 71/100 from (min_le_right _ _).trans (hu.trans h.top))
  have h₁ := h.origin hp hz hu
  have h₂ : z-rate*cost P ρ z (min V z) < G := by
    rcases le_total V z with hs|hs
    · rw [min_eq_left hs]
      exact h.endpoint hp hs hu
    · rw [min_eq_right hs]
      have h₀ := h.entry hp
      have he := chord_gain hp hz (show z ≤ 564/1000 by linarith only [hs,h.edge]) hs h₀.1 h₀.2
      have hm : cost P ρ z z = -Pulse.width P ρ z := by
        unfold cost Pulse.width
        rw [sub_self,cos_zero,sin_zero];ring
      rw [hm]
      linarith only [he]
  rcases min_choice (cost P ρ z 0) (cost P ρ z (min V z)) with h₃|h₃ <;>
    rw [h₃] at hh <;>linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hh rate_pos.le]

private theorem negative_charge (s : Scene X Y p r v A B e f)
    (n : Near X Y p r v P ρ) (h : Ends P ρ V L G) (hg : 9/100 ≤ G)
    (he : 0 ≤ -e) (he' : -e ≤ π/4) (hm : fee X Y (-e) ≤ B-1/2)
    (hv : v-e ≤ 0) : gain e B v < G := by
  have hs := quarter_sin he he'
  have hs' : 0 ≤ sin (-e) := by linarith only [hs,he]
  have hh : 267/1000*(-e)-(X-1/2) ≤ B-1/2 := by
    unfold fee at hm
    linarith only [hm,hs,mul_le_mul_of_nonneg_right s.y hs',mul_le_mul_of_nonneg_left
      (cos_le_one (-e)) (sub_nonneg.mpr s.x.le)]
  have hx := mul_le_mul_of_nonneg_left hh rate_pos.le
  unfold gain
  rcases le_total (-(2/5)) v with ht|ht
  · have h₀ := (h.entry (by linarith only [n.slab.pl,n.slab.radius])).1
    linarith only [h₀,hv,hx,mul_nonneg rate_pos.le he,mul_le_mul_of_nonneg_left
      (n.negative_width (by linarith only [he,hv]) ht) rate_pos.le]
  · linarith only [hg,ht,hv,hx,mul_le_mul_of_nonneg_left s.hi rate_pos.le,rate_bounds.2,
      mul_le_mul_of_nonneg_right rate_bounds.1 he]

theorem Scene.high (s : Scene X Y p r v A B e f)
    (n : Near X Y p r v P ρ) (h : Ends P ρ V L G) (hg : 9/100 ≤ G)
    (hl : G+rate*(B-1/2) ≤ L) (hv : v ≤ V) :
    gain e B v < G := by
  have hp : 3/2 ≤ P := by linarith only [n.slab.pl,n.slab.radius]
  rcases s.dichotomy with hh|⟨he,he',hm⟩
  · rcases le_total 0 v with hv'|hv'
    · have hb := h.entry hp
      have hi := chord_gain hp hv' n.hi' hv hb.1 hb.2
      linarith only [hh,hi,mul_le_mul_of_nonneg_left (n.positive_width hv') rate_pos.le]
    rcases le_total (-(2/5)) v with ht|ht
    · linarith only [hh,hv',(h.entry hp).1,mul_le_mul_of_nonneg_left
        (n.negative_width hv' ht) rate_pos.le]
    · linarith only [hh,hg,ht,mul_le_mul_of_nonneg_left s.hi rate_pos.le,rate_bounds.2]
  rcases le_total (v-e) 0 with hn|hn
  · exact negative_charge s n h hg he he' hm hn
  let z := min (v-e) L
  have hz : 0 ≤ z := le_min hn (h.nonneg.trans h.before)
  have hu : z ≤ L := min_le_right _ _
  have hw : v ≤ z := le_min (by linarith only [he]) (hv.trans h.before)
  have hd : z-v ≤ -e := by linarith only [show z ≤ v-e from min_le_left _ _]
  have hf := fee_mono s.x.le s.y (sub_nonneg.mpr hw) hd he'
  have ht : z-rate*(B-1/2) < G := by
    rcases le_total 0 v with hv'|hv'
    · have hk := h.small hp n.slab.min hz hu hv' hv hw
      have ha := n.positive_fee hv' hz (hu.trans h.top) (sub_nonneg.mpr hw) (hd.trans he')
      linarith only [hk,mul_le_mul_of_nonneg_left (ha.trans (hf.trans hm)) rate_pos.le]
    · have hk := h.origin hp hz hu
      have ha := n.negative_fee hv' hz (hu.trans h.top) (hd.trans he')
      linarith only [hk,mul_le_mul_of_nonneg_left (ha.trans (hf.trans hm)) rate_pos.le]
  unfold gain
  unfold z at ht
  rcases min_choice (v-e) L with h₁|h₁ <;>rw [h₁] at ht <;>linarith only [ht,hl]

end
end ElevenPilot.Badge.Pulse
