module
public import BadgeOpposite
public import BadgeRise
@[expose] public section

/-!
## Excluding the low end of the exceptional chart

The short opening beyond the other two inner squares forces a
quantitative surplus if the exceptional anchor has X ≤ 1/2.
The backward starter normal or its center ray then suffices.
-/
namespace ElevenPilot.Badge
open Real Twelve ElevenOuter Pressure
noncomputable section
set_option maxHeartbeats 2500000

variable {q t u : Square} {b c : Bool}

theorem Ridge.total {v : ℝ} (h : Ridge q t u b c)
    (hq : Pressure224.certified.Entry (mirror (jump q 1)) v) :
    let e := t.θ-q.θ+axis b-π
    let f := u.θ-t.θ+axis (!b)+axis c-π
    (e+rate*(q.a+(face (mirror t) b).a-1))+
    (f+rate*((face t (!b)).a+(face (mirror u) c).a-1))+v+200*turnUnit ≤ rate*(q.a+1/2) := by
  have x := balance Pressure224.certified h (h.first.lead_forward 167940)
    (Pressure224.certified.entry h.rightPath.left (h.third.lead_forward 167940))
    hq ((h.second.lift 1).lead 167940)
  have eq : (face (jump t 1) (!b)).a=(face t (!b)).a := by cases b <;> rfl
  rw [eq] at x
  dsimp only
  unfold rate tick at *
  push_cast at x ⊢
  have hp : 184320*turnUnit = π := by unfold turnUnit;ring
  linarith only [x,hp]

private theorem linear {e f g P F J T Y : ℝ}
    (hg : g=e+f) (ht : P+J+T ≤ g)
    (hp : 19/100*e ≤ P ∧ 65/100*e ≤ P)
    (hf : 0 ≤ F) (hf' : 59/100*f ≤ F)
    (hj : (0 ≤ g → g-J ≤ 70/100*g) ∧
      (g ≤ 0 ∨ Y ≤ 18/100 → g-J ≤ 51/100*g)) :
    82/100*T ≤ P+F ∧ (Y ≤ 18/100 → 114/100*T ≤ P+F) := by
  constructor
  · rcases le_total 0 g with hm|hm
    · linarith only [hg,ht,hp.1,hp.2,hf,hf',hj.1 hm]
    · linarith only [hg,ht,hp.1,hp.2,hf,hf',hj.2 (.inl hm)]
  · intro h
    linarith only [hg,ht,hp.1,hp.2,hf,hf',hj.2 (.inr h)]

theorem Ridge.excess (h : Ridge q t u b c) (hx : q.a ≤ 522/1000) (hy : 6/100 < q.b) :
    let e := t.θ-q.θ+axis b-π
    let f := u.θ-t.θ+axis (!b)+axis c-π
    let M := (e+rate*(q.a+(face (mirror t) b).a-1))+
      (f+rate*((face t (!b)).a+(face (mirror u) c).a-1))
    82/100*(77/1000+rate*(1-2*q.a)) ≤ M ∧
      (q.b ≤ 18/100 → 114/100*(77/1000+rate*(1-2*q.a)) ≤ M) := by
  have d := h.cross (by linarith only [hx]) hy
  have hv := opening (c:=c) h.short h.first d.1
  have ho := h.opposite hx hy
  have hi := h.rise
  dsimp only at hi ho ⊢
  exact linear (T:=77/1000+rate*(1-2*q.a)) (by linarith only [axis_flip b])
    (by linarith only [hv,axis_flip b]) (h.axial.slope hy.le) (nominal_pair h) hi ho

theorem Ridge.surplus (h : Ridge q t u b c) (hx : q.a ≤ 1/2) (hy : 6/100 < q.b) :
    let e := t.θ-q.θ+axis b-π
    let f := u.θ-t.θ+axis (!b)+axis c-π
    let M := (e+rate*(q.a+(face (mirror t) b).a-1))+
      (f+rate*((face t (!b)).a+(face (mirror u) c).a-1))
    54/1000+2*(1/2-q.a) ≤ M ∧ (q.b ≤ 18/100 → 85/1000+2*(1/2-q.a) ≤ M) := by
  have hk := h.excess (by linarith only [hx]) hy
  dsimp only at hk ⊢
  have h₀ := mul_le_mul_of_nonneg_left rate_bounds.1
    (show 0 ≤ 1-2*q.a by linarith only [hx])
  exact ⟨by linarith only [hk.1,h₀,hx],fun hm => by linarith only [hk.2 hm,h₀,hx]⟩

private theorem bearing_lower {X Y : ℝ} (hx : 45/100 ≤ X) (hX : X ≤ 1/2)
    (hy : -(1/5) ≤ Y) (hY : Y ≤ 0) : -Y ≤ beta X (-Y) := by
  have hx' : 0 < X := by linarith only [hx]
  have hb : 0 ≤ beta X (-Y) := arctan_nonneg.mpr
    (div_nonneg (neg_nonneg.mpr hY) hx'.le)
  have hb' : beta X (-Y) ≤ 1/2 :=
    le_trans (arctan_le_self (div_nonneg (neg_nonneg.mpr hY) hx'.le))
      ((div_le_iff₀ hx').mpr (by linarith only [hy,hx]))
  have hc : 1/2 ≤ cos (beta X (-Y)) := by
    linarith only [one_sub_sq_div_two_le_cos (x:=beta X (-Y)),pow_le_pow_left₀ hb hb' 2]
  have hv : X*sin (beta X (-Y)) = -Y*cos (beta X (-Y)) := by
    have h : tan (beta X (-Y)) = -Y/X := tan_arctan _
    rw [tan_eq_sin_div_cos,div_eq_div_iff (by linarith only [hc]) hx'.ne'] at h
    linarith only [h]
  linarith only [hv,mul_le_mul_of_nonneg_left hc (neg_nonneg.mpr hY),
    mul_le_mul_of_nonneg_left (sin_le hb) hx'.le,mul_le_mul_of_nonneg_right hX hb]

private theorem bearing_limit {X Y : ℝ} (hx : 45/100 ≤ X) (hy : 0 ≤ Y)
    (hY : Y ≤ 12/100) : -(27/100) ≤ beta X (-Y) := by
  have hx' : 0 < X := by linarith only [hx]
  rw [beta,neg_div,arctan_neg,neg_le_neg_iff]
  exact le_trans (arctan_le_self (div_nonneg hy hx'.le))
     ((div_le_iff₀ hx').mpr (by linarith only [hx,hY]))

private theorem central_low {X Y A B e : ℝ} (h : Axial X Y A B e)
    (hx : X ≤ 1/2) (hy : Y ≤ 6/100) :
    -(197/1000) ≤ e+rate*(B-1/2)+beta X (-Y) := by
  have h₀ : -(134/1000) ≤ beta X (-Y) := by
    rcases le_total 0 Y with hh|hh
    · have hx' : 0 < X := by linarith only [h.x]
      rw [beta,neg_div,arctan_neg,neg_le_neg_iff]
      exact le_trans (arctan_le_self (div_nonneg hh hx'.le))
        ((div_le_iff₀ hx').mpr (by linarith only [h.x,hy]))
    · linarith only [bearing_lower h.x hx h.y hh,hh]
  have hx' := mul_le_mul_of_nonneg_left hx rate_pos.le
  rcases le_total 0 e with hm|hm
  · linarith only [h₀,hx',hm,mul_le_mul_of_nonneg_left (h.nonnegative hm) rate_pos.le,
      mul_le_mul_of_nonneg_right rate_bounds.2 hm]
  have hn : 0 ≤ -e := by linarith only [hm]
  rcases h.decrease hm with hp|hp
  · linarith only [h₀,hx',hn,mul_le_mul_of_nonneg_left hp rate_pos.le,
      mul_le_mul_of_nonneg_right rate_bounds.1 hn]
  have hu : -e ≤ 4/5 := by linarith only [h.le,pi_lt_d20]
  have hd : 89/100*(-e) ≤ sin (-e) := by
    linarith only [sin_ge_sub_cube hn,hn,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hu 2) hn]
  have hs : 0 ≤ sin (-e) := by linarith only [hd,hn]
  have hc := cos_nonneg_of_mem_Icc (show -e ∈ Set.Icc (-(π/2)) (π/2)
    from ⟨by linarith only [hn,pi_pos],by linarith only [hu,pi_gt_d20]⟩)
  have hh : (Y+1/2)*sin (-e) ≤ B-1/2 := by
    linarith only [hp,mul_le_mul_of_nonneg_right hx hc]
  rcases le_total 0 Y with hY|hY
  · have h₁ : 1/2*sin (-e) ≤ B-1/2 := by linarith only [hh,mul_nonneg hY hs]
    have h₂ : -e ≤ 36/100 := by linarith only [hd,h₁,h.bmax]
    have h₃ : 97/100*(-e) ≤ sin (-e) := by
      linarith only [sin_ge_sub_cube hn,hn,
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn h₂ 2) hn]
    linarith only [h₀,h₂,h₃,mul_le_mul_of_nonneg_left h₁ rate_pos.le,
      mul_le_mul_of_nonneg_right rate_bounds.1 hs]
  · have h₁ : -e ≤ 60/100 := by
      linarith only [hd,hh,h.bmax,mul_le_mul_of_nonneg_right h.y hs]
    have h₂ : 1/2*sin (-e)+6/10*Y ≤ B-1/2 := by
      linarith only [hh,mul_le_mul_of_nonpos_left ((sin_le hn).trans h₁) hY]
    have h₃ : 0 ≤ B-1/2 := by linarith only [hh,hs,mul_le_mul_of_nonneg_right h.y hs]
    linarith only [bearing_lower h.x hx h.y hY,h₁,h₂,hd,h.y,
      mul_le_mul_of_nonneg_right rate_bounds.1 h₃]

theorem Ridge.above_half (h : Ridge q t u b c) : 1/2 < q.a := by
  by_contra! hx
  have hh : 191/100 ≤ tick 112100 := by unfold tick turnUnit;push_cast;linarith only [pi_gt_d20]
  rcases le_or_gt q.b (6/100) with hy|hy
  · linarith only [hh,central_low h.axial hx hy,h.central,rate_bounds.2]
  have hs := h.surplus hx hy
  dsimp only at hs
  rcases le_total q.b (12/100) with h₀|h₀
  · have hc := h.total (Pressure224.center _)
    dsimp only at hc
    change _ + (beta q.a (-q.b)+tick 111900) + _ ≤ _ at hc
    have h₁ : tick 111900+200*turnUnit=tick 112100 := by unfold tick;push_cast;ring
    linarith only [hh,h₁,hc,hs.2 (by linarith only [h₀]),rate_bounds.2,hx,
      mul_le_mul_of_nonneg_left hx rate_pos.le,
      bearing_limit h.x (by linarith only [hy]) h₀]
  rcases le_total q.b (18/100) with h₁|h₁
  · have hc := h.total (Pressure224.certified.entry h.leftPath.reflect.left
      (h.early hx (E:=85/1000) (.inl ⟨le_rfl,h₀⟩)))
    dsimp only at hc
    linarith only [hc,hs.2 h₁,turnUnit_pos]
  · have hc := h.total (Pressure224.certified.entry h.leftPath.reflect.left
      (h.early hx (E:=54/1000) (.inr ⟨le_rfl,h₁⟩)))
    dsimp only at hc
    linarith only [hc,hs.1,turnUnit_pos]

end
end ElevenPilot.Badge
