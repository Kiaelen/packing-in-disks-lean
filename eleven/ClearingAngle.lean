module
public import ClearingWall
public import ClearingPass
public import RimEntry
@[expose] public section

/-! ## From ordered center rays to bounds on a signed frame gap -/
namespace ElevenPilot.Clearing
open Real Twelve Short ElevenOuter Pressure
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def sector (Q : Hull) (f : Bool) (k : ℤ) : Bool :=
  decide (-2880 < k ∧ k < 2880 ∧ Q.peak (fun v => -Chord.height (sign f*v.y) (-v.x) k) ≤ 0)

theorem sector_sound {Q : Hull} {f : Bool} {k : ℤ} {q : Square}
    (hn : 0 < localX q) (hw : Holds Q q) (ok : sector Q f k=true) :
    degrees k ≤ beta q.a ((sign f:ℝ)*q.b) := by
  obtain ⟨hl,hh,h'⟩ := of_decide_eq_true ok
  have ht : |degrees k| < π/2 := by
    have a := degrees_mono (show k≤2879 by omega)
    have b := degrees_mono (show -2879≤k by omega)
    rw [abs_lt]
    unfold degrees Three.unit at a b ⊢
    push_cast at a b
    exact ⟨by linarith only [b,pi_pos],by linarith only [a,pi_pos]⟩
  have hr := Hull.Fits.bound hw
    (fun x y => 100000000*(x*sin (degrees k)-sign f*y*cos (degrees k)))
    (fun z => -Chord.height (sign f*z.y) (-z.x) k)
    (100000000*sin (degrees k)) (-100000000*sign f*cos (degrees k)) 0
    (fun _ _ => by ring) (by
      intro z
      have z₁ := Chord.height_bound (sign f*z.y) (-z.x) k (by omega) (by omega)
      unfold Chord.H Chord.projection at z₁
      push_cast at z₁ ⊢
      linarith only [z₁])
  have hz := hr.trans ((Int.cast_nonpos (R:=ℝ)).mpr h')
  unfold localX at hn hz
  unfold localY at hz
  have hs : tan (degrees k) ≤ (sign f:ℝ)*q.b/q.a := by
    rw [tan_eq_sin_div_cos,div_le_div_iff₀ (cos_pos_of_mem_Ioo (abs_lt.mp ht))
      (show 0<q.a by linarith only [hn])]
    linarith only [hz]
  have hm := arctan_mono hs
  rw [arctan_tan (abs_lt.mp ht).1 (abs_lt.mp ht).2] at hm
  exact hm

structure Panel where
  bin : Bin
  shape : Hull
  l : ℤ
  h : ℤ

def Panel.valid (P : Panel) (N : ℤ) (V : List Ray) : Bool :=
  P.shape.valid N V P.bin && sector P.shape false P.l && sector P.shape true (-P.h)

structure Panel.Covers (P : Panel) (q : Square) (z : ℝ) : Prop where
  bounds : P.bin.Contains q z
  points : Holds P.shape q
  size : wide q
  low : degrees P.l ≤ beta q.a q.b
  high : beta q.a q.b ≤ degrees P.h

variable {P Q : Panel} {q p : Square} {d : ℤ} {z : ℝ}
theorem Panel.sound {N : ℤ} {V : List Ray} (h : Ground N V q) (s : wide q)
    (b : P.bin.Contains q z) (c : P.valid N V=true) : P.Covers q z := by
  simp only [valid,Bool.and_eq_true] at c
  have a := Hull.valid_sound h b c.1.1
  have l := sector_sound h.positive a c.1.2
  have t := sector_sound h.positive a c.2
  simp [sign] at l
  simp [sign,beta_neg,degrees_neg] at t
  exact ⟨b,a,s,l,t⟩

def Panel.interval (P Q : Panel) (d a b : ℤ) : Bool :=
  decide ((32*(a-P.l+Q.h) ≤ d ∨ -(unit16 (-a)) ≤ 10000000000*(Q.bin.t-P.bin.T)) ∧
    10000000000*(Q.bin.T-P.bin.t) < unit16 b)

theorem Panel.interval_sound (hv : P.Covers q z) (hw : Q.Covers p z)
    (hk : Link q p d) {a b : ℤ} (ok : P.interval Q d a b=true) :
    degrees a ≤ p.θ-q.θ ∧ p.θ-q.θ < degrees b := by
  obtain ⟨l,h⟩ := of_decide_eq_true ok
  have lt := hv.bounds.t
  have ht := hw.bounds.T
  have tl := hw.bounds.t
  have th := hv.bounds.T
  unfold rot at lt ht tl th
  constructor
  · rcases l with l|l
    · have e := tick_mono l
      have f := hk.ordered
      have g := hv.low
      have j := hw.high
      unfold direction at f
      unfold degrees Three.unit at g j ⊢
      unfold tick turnUnit at f e
      push_cast at e
      linarith only [e,f,g,j]
    · have e := Int.cast_le (R:=ℝ) |>.mpr l
      have f := unit16_le (-a)
      rw [degrees_neg] at f
      push_cast at e
      linarith only [f,e,tl,th]
  · have e := Int.cast_lt (R:=ℝ) |>.mpr h
    push_cast at e
    linarith only [e,unit16_le b,lt,ht]

end
end ElevenPilot.Clearing
