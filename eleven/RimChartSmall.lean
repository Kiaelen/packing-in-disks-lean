module
public import RimChartBoard
public import ShortFinal
@[expose] public section

/-! ## The remaining two outer seats and the vertically sliding square -/
namespace ElevenPilot.Clearing.Chart
open Real Twelve ElevenRoot Quadratic
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

private theorem shortSeat {P : Short.Vertex} {q : Square} {a X Y : ℝ}
    (h : Short.Relaxed.Near P q a) (hx : |X-P.Y| ≤ 1/1000000)
    (hy : |Y+P.X| ≤ 1/1000000) :
    Near ⟨X,Y,1,0⟩ (orient (anchorTile q (a-π)) 1) := by
  obtain ⟨ha,hs,h₁,h₂⟩ := h
  have hc := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at hc
  have hh : 0 ≤ cos (q.θ-a-π/2) := by
    linarith only [hc,one_sub_sq_div_two_le_cos (x:=q.θ-a-π/2)]
  rw [cos_sub_pi_div_two] at hh
  rw [sin_sub_pi_div_two,abs_neg] at hs
  constructor <;> simp only [orient,anchorTile,show q.θ-(a-π)=q.θ-a+π by ring,
    cos_add_pi,sin_add_pi]
  · apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp h₁,abs_le.mp hx]
  · apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp h₂,abs_le.mp hy]
  · linarith only [hh]
  · apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp hs]

variable {t : Vec 26} {S : Fin 11 → Square}

theorem short₀ (h : Enclosed t)
    (hp : Short.Relaxed.Near Short.Plus.bStar (S 5) (S 6).θ) (m : ℝ) :
    Near (board t m 5) (fromSeats S 5) := by
  have hc := fromSeed h 10 (-640433) (by decide +kernel)
  have hs := fromSeed h 11 (-1397530) (by decide +kernel)
  exact shortSeat (X:=t 10) (Y:=t 11) hp hc (by
    norm_num [val,Short.Plus.bStar,Short.Vertex.X] at hs ⊢; exact hs)

theorem short₁ (h : Enclosed t)
    (hp : Short.Relaxed.Near Short.Plus.cStar (S 8) (S 6).θ) (m : ℝ) :
    Near (board t m 8) (fromSeats S 8) := by
  have hc := fromSeed h 15 359567 (by decide +kernel)
  have hs := fromSeed h 16 (-1540184) (by decide +kernel)
  exact shortSeat (X:=t 15) (Y:=t 16) hp hc (by
    norm_num [val,Short.Plus.cStar,Short.Vertex.X] at hs ⊢; exact hs)

theorem slide (h : Enclosed t) (hp : |(S 6).a-52377/100000| ≤ 5/1000) :
    Near (board t (fromSeats S 6).y 6) (fromSeats S 6) := by
  have hx := fromSeed h 12 (-523771) (by decide +kernel)
  norm_num [val] at hx
  rw [slider_fixed]
  change Near ⟨t 12,-(S 6).b,1,0⟩ ⟨-(S 6).a,-(S 6).b,1,0⟩
  constructor <;> norm_num
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp hp,abs_le.mp hx]

end
end ElevenPilot.Clearing.Chart
