module
public import BoostTerminal
@[expose] public section

namespace ElevenPilot.Pressure.Boost
open Real Twelve
noncomputable section
set_option maxHeartbeats 2600000

variable {g q t : Square} {b c : Bool} {v w d e z : ℝ}

structure Ends (q t : Square) (e : ℝ) : Prop where
  start : Tight q
  finish : Tight t
  free : 0 ≤ e+rate*(q.a+t.a-1)
  used : e+rate*(q.a+t.a-1) ≤ tick 2048
  due : 0 ≤ e+11/2*(q.a+t.a-1)

theorem Ends.short {q t : Square} (h : Ends q t e) :
    99/100 ≤ q.a+t.a ∧ e ≤ 7/100 ∧ 33/100 ≤ q.a ∧ 33/100 ≤ t.a := by
  have ht : tick 2048 ≤ 35/1000 := by
    norm_num [tick,turnUnit]; linarith only [pi_lt_d20]
  have h₀ : 99/100 ≤ q.a+t.a := by
    by_contra! he
    linarith only [h.used,h.due,ht,he,mul_le_mul_of_nonpos_right rate_bounds.2
      (show q.a+t.a-1 ≤ 0 by linarith only [he])]
  have h₁ := mul_le_mul_of_nonneg_left
    (show -(1/100) ≤ q.a+t.a-1 by linarith only [h₀]) rate_pos.le
  exact ⟨h₀,by linarith only [h.used,ht,h₁,rate_bounds.2],
    by linarith only [h₀,h.finish.X],by linarith only [h₀,h.start.X]⟩

theorem Ends.prices (h : Ends q t e) (hg : Rim.Seven g z)
    (he : e+(q.θ-g.θ)=π-rate*(t.a+1/2)-(g.θ-z))
    (hp : ∀ p, g.inside p → ¬ q.inside p) :
    rate*(2-t.a-g.a) ≤ e+(q.θ-g.θ) ∧ 10/3*(2-t.a-g.a) ≤ e+(q.θ-g.θ) := by
  have hu : rate*(2-t.a-g.a) ≤ e+(q.θ-g.θ) := by
    have hk : tick 16480=2*rate-π := by norm_num [rate,tick,turnUnit];ring
    linarith only [hg.outgoing,he,hk]
  refine ⟨hu,?_⟩
  rcases le_total (2-t.a-g.a) 0 with hn|hn
  · linarith only [hu,hn,mul_le_mul_of_nonpos_right rate_bounds.2 hn]
  have hd : -(7/100) ≤ q.θ-g.θ := by
    linarith only [hu,h.short.2.1,mul_nonneg rate_pos.le hn]
  have h₀ := mul_le_mul_of_nonneg_right rate_bounds.1
    (show 0 ≤ 3/2-q.a by linarith only [h.start.X])
  have hs : q.θ-g.θ ≤ 171/100*q.a-522/1000 := by
    have h₁ : tick 64512 = 35/100*π := by norm_num [tick,turnUnit];ring
    linarith only [h₀,h.free,he,hg.low,h₁,pi_lt_d20]
  have hx : q.θ-g.θ ≤ 83/100*g.b-54/1000 := by
    have h₁ : 1428/1000 ≤ tick 83820 := by
      norm_num [tick,turnUnit]; linarith only [pi_gt_d20]
    linarith only [h₀,h.free,he,hg.incoming,h₁,h.start.X,pi_lt_d20]
  have hy := terminal h.start hg hp hd (by linarith only [hs,h.start.X]) hs hx
  have ht : 10/3*(1-q.a-t.a) ≤ e := by
    rcases le_total 0 (q.a+t.a-1) with hz|hz
    · linarith only [h.free,hz,mul_le_mul_of_nonneg_right rate_bounds.2 hz]
    · linarith only [h.due,hz]
  linarith only [ht,hy]

theorem open_ends (h : Seam.GapInfo q t b c)
    (sep : ∀ p, q.inside p → ¬t.inside p) :
    Ends (face q b) (face (mirror t) c) (t.θ-q.θ+axis b+axis c-π) := by
  obtain ⟨hl,hr⟩ := h.cost
  have hd := demand sep h.left.toRegular h.right.toRegular h.aligned hr
  unfold Seam.residual Seam.fee at hl hr
  exact ⟨h.left,h.right,by linarith only [hl],by linarith only [hr],by linarith only [hd]⟩

theorem Ends.lift (h : Ends q t e) (i : ℤ) : Ends (jump q i) t e := by
  have ht : Tight (jump q i) := h.start.lift (q:=q) (b:=false) i
  exact ⟨ht,h.finish,h.free,h.used,h.due⟩

theorem Ends.swap (h : Ends q t e) : Ends t q e := by
  refine ⟨h.finish,h.start,?_,?_,?_⟩ <;> rw [add_comm t.a q.a]
  · exact h.free
  · exact h.used
  · exact h.due

end
end ElevenPilot.Pressure.Boost
