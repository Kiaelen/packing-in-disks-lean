module
public import PulseRange
@[expose] public section

/-! ## Interval exclusion by angular order or separation -/
namespace ElevenPilot.Badge.Pulse
open Real Twelve Twelve.Three
set_option maxHeartbeats 2200000

def along (x y t : Span) := (x.times t.cosine).plus (y.times t.sine)
def across (x y t : Span) := (x.times t.sine).plus (y.times t.cosine).minus
def dist (x d : Span) := (x.times ⟨100000000,100000000⟩).plus d.minus

def blocked (w : Cell) (x y t : Span) : Bool :=
  let p : Span := ⟨w.a,w.c⟩
  let r : Span := ⟨w.b,w.d⟩
  let d := along p r t
  let j := across p r t
  decide (t.absmax ≤ 2880 ∧
    ((y.times d).hi < (x.times j).lo ∨
      ((dist x d).absmax < t.support ∧ (dist y j).absmax < t.support ∧
       (dist p (along x y t)).absmax < t.support ∧
       (dist r (across x y t)).absmax < t.support)))

variable {x y t d : Span} {X Y p r v a u : ℝ}

theorem along_has (hx : x.Has (100000*X)) (hy : y.Has (100000*Y))
    (ht : t.Angle v) (hz : t.absmax ≤ 2880) :
    (along x y t).Has (10^13*D X Y v) := by
  have h := (hx.times (ht.cosine hz)).plus (hy.times (ht.sine hz))
  rw [show 10^13*D X Y v = 100000*X*(10^8*cos v)+100000*Y*(10^8*sin v) by unfold D;ring]
  exact h

theorem across_has (hx : x.Has (100000*X)) (hy : y.Has (100000*Y))
    (ht : t.Angle v) (hz : t.absmax ≤ 2880) :
    (across x y t).Has (10^13*J X Y v) := by
  have h := (hx.times (ht.sine hz)).plus (hy.times (ht.cosine hz)).minus
  rw [show 10^13*J X Y v = 100000*X*(10^8*sin v)+-(100000*Y*(10^8*cos v)) by
    unfold J;ring]
  exact h

theorem dist_lt (hx : x.Has (100000*a)) (hd : d.Has (10^13*u))
    (ht : t.Angle v) (hz : t.absmax ≤ 2880) (hm : (dist x d).absmax < t.support) :
    |a-u| < (1+|cos v|+|sin v|)/2 := by
  have hu : Span.Has ⟨100000000,100000000⟩ (10^8) := by norm_num [Span.Has]
  have he : (dist x d).Has (10^13*(a-u)) := by
    rw [show 10^13*(a-u)=100000*a*10^8+-(10^13*u) by ring]
    exact (hx.times hu).plus hd.minus
  have hl := lt_of_le_of_lt he.abs ((Int.cast_lt (R:=ℝ)).mpr hm)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 10^13)] at hl
  apply lt_of_mul_lt_mul_left _ (by norm_num : (0:ℝ) ≤ 10^13)
  exact lt_of_lt_of_le hl (ht.support hz)

theorem blocked_sound {w : Cell} (s : View X Y p r v) (hv : -(14/10) ≤ v)
    (hp : Span.Has ⟨w.a,w.c⟩ (100000*p)) (hr : Span.Has ⟨w.b,w.d⟩ (100000*r))
    (hx : x.Has (100000*X)) (hy : y.Has (100000*Y)) (ht : t.Angle v)
    (h : blocked w x y t = true) : False := by
  unfold blocked at h
  dsimp only at h
  replace h := of_decide_eq_true h
  obtain ⟨hz,h⟩ := h
  have hd := along_has hp hr ht hz
  have hj := across_has hp hr ht hz
  rcases h with hl|⟨h₀,h₁,h₂,h₃⟩
  · have he := lt_of_le_of_lt (hy.times hd).2 ((Int.cast_lt (R:=ℝ)).mpr hl)
    linarith only [he,(hx.times hj).1,s.ordered hv]
  · have a₀ := dist_lt hx hd ht hz h₀
    rw [abs_sub_comm] at a₀
    have a₁ := dist_lt hy hj ht hz h₁
    have a₂ := dist_lt hp (along_has hx hy ht hz) ht hz h₂
    have a₃ := dist_lt hr (across_has hx hy ht hz) ht hz h₃
    rcases s.sat with he|he|he|he
    · exact (not_lt_of_ge he) a₀
    · exact (not_lt_of_ge he) a₁
    · exact (not_lt_of_ge he) a₂
    · exact (not_lt_of_ge he) a₃

end ElevenPilot.Badge.Pulse
