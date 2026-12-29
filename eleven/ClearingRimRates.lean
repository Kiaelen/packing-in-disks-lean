module
public import ClearingRimCore
@[expose] public section

/-! ## Two one-sided prices from the ninth square

No shape or angle assumption on the third inner square enters these
inequalities. The coordinate cutoffs are in side lengths.
-/
namespace ElevenPilot.Clearing
open Real Twelve Pressure EdgeBound
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {F : Sites} {q : Square}

theorem Carrier.rate14 (c : Carrier q F) (h : Outside F)
    (hx : (F 6).a ≤ 1435/1000) : Low F (14/10) := by
  let e := π+(F 0).θ-q.θ
  let d := q.θ-(F 6).θ
  have eq : e+d=π+(F 0).θ-(F 6).θ := by unfold e d; ring
  have a := c.ends.start
  have b := c.nearEnd h
  have w : (F 0).b ≤ -36/100 := by linarith only [h.barrier]
  have v : (F 0).a ≤ 658/1000 := h.t.X
  have free : 0 ≤ e+rate*(q.a+(F 0).a-1) := c.ends.free
  have due : 0 ≤ e+11/2*(q.a+(F 0).a-1) := c.ends.due
  have cap : 4*(1+q.a-(F 6).a) ≤ d := b.strong c.gq
  have endE : e ≤ 7/100 := c.ends.short.2.1
  unfold Low
  rw [←eq]
  by_contra! bad
  have over : 2-(F 0).a-(F 6).a < 0 := by linarith only [bad,h.prices.2,eq]
  have p : -(16/100) ≤ e+d := by
    linarith only [h.prices.1,eq,v,hx,mul_le_mul_of_nonpos_right rate_bounds.2 over.le]
  have x : q.a ≤ 45/100 := by
    by_contra! u
    have s : 0 ≤ q.a+(F 0).a-1 := by linarith only [u,over,hx]
    linarith only [u,v,hx,bad,cap,free,mul_le_mul_of_nonneg_right rate_bounds.2 s]
  have y : 30/100 ≤ q.b := by
    rcases a.sum with t|t <;> linarith only [t,x]
  have el : -26/100 ≤ e := by
    rcases le_total 0 (q.a+(F 0).a-1) with r|r
    · linarith only [v,x,free,mul_le_mul_of_nonneg_right rate_bounds.2 r]
    linarith only [due,r]
  have ea : 1-q.a-(F 0).a ≤ 72/100*e - 1/2*max 0 e := by
    rcases le_total 0 e with m|m
    · rw [max_eq_right m]
      linarith only [m,due]
    rw [max_eq_left m, mul_zero,sub_zero]
    exact facing c.qt a h.t b.left (by linarith only [y]) h.tx w rfl el m
  have a₀ : 1-q.a-(F 0).a ≤ (1/(14/10))*e - 1/4*max 0 e := by
    rcases le_total 0 e with m|m
    · rw [max_eq_right m] at ea ⊢
      linarith only [ea,m]
    rw [max_eq_left m] at ea ⊢
    linarith only [ea,m]
  rcases le_total 0 d with hd|hd
  · linarith only [cap,hd,a₀,bad,le_max_left 0 e]
  have dl : -(23/100) ≤ d := by linarith only [p,endE]
  have sn : sin d ≤ 99/100*d := EdgeBound.sine dl hd (by norm_num)
  have cr := correction dl hd p
  have gy : 265/1000 ≤ (F 6).b := by linarith only [h.seven.sum,hx]
  have n := EdgeBound.outer b c.gq x y gy rfl (show sin d ≤ 0 by linarith only [hd,sn])
  rcases n with n|n <;>
    linarith only [bad,a₀,n,sn,cr,hd,le_max_left 0 e]

theorem Carrier.rate16 (c : Carrier q F) (h : Outside F)
    (hx : (F 6).a ≤ 148/100) : Low F (16/10) := by
  let e := π+(F 0).θ-q.θ
  let d := q.θ-(F 6).θ
  have eq : e+d=π+(F 0).θ-(F 6).θ := by unfold e d; ring
  have a := c.ends.start
  have b := c.nearEnd h
  have w : (F 0).b ≤ -36/100 := by linarith only [h.barrier]
  have v : (F 0).a ≤ 658/1000 := h.t.X
  have free : 0 ≤ e+rate*(q.a+(F 0).a-1) := c.ends.free
  have due : 0 ≤ e+11/2*(q.a+(F 0).a-1) := c.ends.due
  have cap : 4*(1+q.a-(F 6).a) ≤ d := b.strong c.gq
  have endE : e ≤ 7/100 := c.ends.short.2.1
  unfold Low
  rw [←eq]
  by_contra! bad
  have over : 2-(F 0).a-(F 6).a < 0 := by linarith only [bad,h.prices.2,eq]
  have p : -(237/1000) ≤ e+d := by
    linarith only [h.prices.1,eq,v,hx,mul_le_mul_of_nonpos_right rate_bounds.2 over.le]
  have x : q.a ≤ 49/100 := by
    by_contra! u
    have s : 0 ≤ q.a+(F 0).a-1 := by linarith only [u,over,hx]
    linarith only [u,v,hx,bad,cap,free,mul_le_mul_of_nonneg_right rate_bounds.2 s]
  have y : 26/100 ≤ q.b := by
    rcases a.sum with t|t <;> linarith only [t,x]
  have el : -26/100 ≤ e := by
    rcases le_total 0 (q.a+(F 0).a-1) with r|r
    · linarith only [v,x,free,mul_le_mul_of_nonneg_right rate_bounds.2 r]
    linarith only [due,r]
  have ea : 1-q.a-(F 0).a ≤ 72/100*e - 1/2*max 0 e := by
    rcases le_total 0 e with m|m
    · rw [max_eq_right m]
      linarith only [m,due]
    rw [max_eq_left m, mul_zero,sub_zero]
    exact facing c.qt a h.t b.left (by linarith only [y]) h.tx w rfl el m
  have a₀ : 1-q.a-(F 0).a ≤ (1/(16/10))*e - 1/4*max 0 e := by
    rcases le_total 0 e with m|m
    · rw [max_eq_right m] at ea ⊢
      linarith only [ea,m]
    rw [max_eq_left m] at ea ⊢
    linarith only [ea,m]
  rcases le_total 0 d with hd|hd
  · linarith only [cap,hd,a₀,bad,le_max_left 0 e]
  have dl : -(307/1000) ≤ d := by linarith only [p,endE]
  have sn : sin d ≤ 984/1000*d := EdgeBound.sine dl hd (by norm_num)
  have cr := correction dl hd p
  have gy : 22/100 ≤ (F 6).b := by linarith only [h.seven.sum,hx]
  have n := EdgeBound.outer b c.gq x y gy rfl (show sin d ≤ 0 by linarith only [hd,sn])
  rcases n with n|n <;>
    linarith only [bad,a₀,n,sn,cr,hd,le_max_left 0 e]

end
end ElevenPilot.Clearing
