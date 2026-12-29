module
public import SeamLane
@[expose] public section

/-! # Bounds in the frame on the fourth site of the long band -/
namespace ElevenPilot.Pressure.Seam
open Real Twelve Twelve.Three StarterPanel
set_option maxHeartbeats 4500000

def limits (u : Region) : Bool :=
  let v := u.box
  decide (u.hi < u.lo ∨ (
    59000 ≤ v.a ∧ 59000 ≤ v.b ∧ v.c ≤ 141000 ∧ v.d ≤ 142500 ∧
    198000 ≤ v.a+v.b ∧ 143000^2 ≤ v.a^2+v.b^2 ∧
    36864 ≤ u.lo ∧ u.hi ≤ 82944 ∧
    8192*100000 ≤ 100000*u.lo-44032*v.d ∧
    100000*u.hi-44032*v.b ≤ 20480*100000))

theorem all_limits : each frame.count (fun i => limits (frame.item i)) = true := by
  decide +kernel

noncomputable section

def fifth (o : Square) : Square := ⟨(face o).a,-(face o).b,(face o).θ⟩

structure Fifth (p : Square) (z : ℝ) : Prop where
  x : 59/100 ≤ p.a
  y : p.b ≤ -59/100
  X : p.a ≤ 141/100
  Y : -(1425/1000) ≤ p.b
  total : 198/100 ≤ p.a-p.b
  radius : (143/100:ℝ)^2 ≤ p.a^2+p.b^2
  low : tick 36864 ≤ p.θ-z
  high : p.θ-z ≤ tick 82944
  enter : tick 8192 ≤ p.θ-z+tick 44032*p.b
  exit : p.θ-z+tick 44032*p.b ≤ tick 20480

theorem fifth_inside (o : Square) (p : Point) : (fifth o).inside p ↔ o.inside p := by
  unfold fifth face
  split
  · simp only [neg_neg]
  · let v : Square := ⟨o.b,-o.a,o.θ+π/2⟩
    have h : turn v = o := by simp [turn,v]
    exact (show v.inside p ↔ o.inside p by rw [←turn_inside v p,h])

theorem Occupied.fifth_bounds {o : Square} {z : ℝ} (h : Occupied o z) :
    Fifth (fifth o) z := by
  obtain ⟨i,hi,r⟩ := h.regions
  have hv := each_sound all_limits i hi
  unfold limits at hv
  dsimp only at hv
  have hc : (frame.item i).lo ≤ (frame.item i).hi := by
    by_contra! hh
    exact not_lt_of_ge (r.lower.trans r.upper)
      (mul_lt_mul_of_pos_right (Int.cast_lt (R:=ℝ) |>.mpr hh) turnUnit_pos)
  have hp := (of_decide_eq_true hv).resolve_left (not_lt.mpr hc)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩ := hp
  have a := Int.cast_le (R:=ℝ) |>.mpr h₁
  have b := Int.cast_le (R:=ℝ) |>.mpr h₂
  have c := Int.cast_le (R:=ℝ) |>.mpr h₃
  have d := Int.cast_le (R:=ℝ) |>.mpr h₄
  have f := Int.cast_le (R:=ℝ) |>.mpr h₅
  have g := Int.cast_le (R:=ℝ) |>.mpr h₆
  have j := Int.cast_le (R:=ℝ) |>.mpr h₉
  have k := Int.cast_le (R:=ℝ) |>.mpr h₁₀
  push_cast at a b c d f g j k
  obtain ⟨la,lb,ha,hb⟩ := r.fits
  unfold fifth
  refine ⟨?_,?_,?_,?_,?_,?_,(tick_mono h₇).trans r.lower,r.upper.trans (tick_mono h₈),?_,?_⟩
  · linarith only [la,a]
  · dsimp; linarith only [lb,b]
  · linarith only [ha,c]
  · dsimp; linarith only [hb,d]
  · dsimp; linarith only [la,lb,f]
  · dsimp
    linarith only [g,pow_le_pow_left₀ (by linarith only [a]) la 2,
      pow_le_pow_left₀ (by linarith only [b]) lb 2]
  · have hl := r.lower
    norm_num [tick] at hl ⊢
    linarith only [hl,mul_le_mul_of_nonneg_right hb turnUnit_pos.le,
      mul_le_mul_of_nonneg_right j turnUnit_pos.le]
  · have hu := r.upper
    norm_num [tick] at hu ⊢
    linarith only [hu,mul_le_mul_of_nonneg_right lb turnUnit_pos.le,
      mul_le_mul_of_nonneg_right k turnUnit_pos.le]

end
end ElevenPilot.Pressure.Seam
