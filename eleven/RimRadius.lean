module
public import RimMiddleBox
public import RimEnds
@[expose] public section

/-!
# Radial information retained by the angular certificates

The extra tests run on the existing leaves, without reevaluating the
trigonometric profile bounds. At the first end the full inequalities
use the common forward origin, not merely a bound on the sum of clocks.
-/
namespace ElevenPilot.Pressure.Rim.Track
open Real Twelve Twelve.Three StarterPanel Ledger
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def firstCaps : Limits := ⟨140,-3,63,74752,101376,98208,105376,44032⟩

def outside (w : Cell) (d : ℤ) :=
  decide (0 ≤ w.a ∧ (1000*d)^2 ≤ w.a^2+(absMin w)^2)

def extra (b : Bool) (w : Cell) (l h : ℤ) :=
  if b then outside w 145 && decide (190000 ≤ w.a+absMin w)
  else outside w 151 && fitsLevel firstCaps w l h

def attached (b : Bool) : Tree → Cell → Bool
  | .stop _ _,_ => true
  | .price x y l h,w => decide (h < l) || extra b (narrow w x y) l h
  | .cut x y v k l r,w =>
    let w' := narrow w x y
    attached b l (halfCell w' v false k) && attached b r (halfCell w' v true k)

noncomputable section

structure Thick (o : Square) : Prop where
  radial : (145/100:ℝ)^2 ≤ o.a^2+o.b^2
  span : 19/10 ≤ o.a+|o.b|

structure First (o : Square) (z : ℝ) : Prop where
  x : 14/10 ≤ o.a
  y : -63/100 ≤ o.b
  Y : o.b ≤ 3/100
  low : tick (-118784) ≤ o.θ-z
  high : o.θ-z ≤ tick (-91136)
  radial : (151/100:ℝ)^2 ≤ o.a^2+o.b^2
  lower : tick (-121856) ≤ o.θ-z+tick 44032*o.b
  upper : o.θ-z+tick 44032*o.b ≤ tick (-114688)

variable {D T : Ledger} {A : ArrayRates} {P : Tree} {z : ℝ}
    {o : Square} {x y l h d : ℤ} {w : Cell}

theorem abs_bound (hw : Three.Fits w o) : (absMin w:ℝ) ≤ 100000*|o.b| := by
  unfold absMin
  push_cast
  refine max_le (by positivity) (max_le ?_ ?_)
  · linarith only [hw.2.1,le_abs_self o.b]
  · linarith only [hw.2.2.2,neg_le_abs o.b]

theorem outside_sound (hw : Three.Fits w o) (hc : outside w d=true) :
    ((d:ℝ)/100)^2 ≤ o.a^2+o.b^2 := by
  rw [outside,decide_eq_true_eq] at hc
  have hl := pow_le_pow_left₀ (Int.cast_nonneg hc.1) hw.1 2
  have ht := pow_le_pow_left₀ (Int.cast_nonneg (le_max_left 0 _)) (abs_bound hw) 2
  have hh := Int.cast_le (R:=ℝ) |>.mpr hc.2
  push_cast at hh
  rw [mul_pow,sq_abs] at ht
  linarith only [hl,ht,hh]

theorem extra3 (hw : Three.Fits w o) (hc : extra true w l h=true) :
    Thick (positive o) := by
  simp only [extra,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hn := outside_sound hw hc.1
  norm_num at hn
  have ha := Int.cast_le (R:=ℝ) |>.mpr hc.2
  push_cast at ha
  have hh : 19/10 ≤ o.a+|o.b| := by linarith only [ha,abs_bound hw,hw.1]
  unfold positive
  split
  · next hy =>
    constructor
    · simp only [Three.turn,neg_sq]
      linarith only [hn]
    · simp only [Three.turn]
      rw [abs_of_neg hy] at hh
      linarith only [hh,le_abs_self o.a]
  · exact ⟨by linarith only [hn],hh⟩

theorem extra2 (hw : Three.Fits w (mirror o))
    (hl : tick l ≤ (mirror o).θ-(-z+tick 16480))
    (hu : (mirror o).θ-(-z+tick 16480) ≤ tick h)
    (hc : extra false w l h=true) : First o z := by
  simp only [extra,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true] at hc
  obtain ⟨hx,hy,hY,ha,hb,hl',hu'⟩ := fits_sound hw hl hu hc.2
  have hn := outside_sound hw hc.1
  norm_num [firstCaps,mirror,tick] at hx hy hY ha hb hl' hu' hn
  constructor <;> norm_num [tick] <;>
    linarith only [hx,hy,hY,ha,hb,hl',hu',hn,turnUnit_pos]

theorem dense3 (ha : recorded A D T .three=true) (hd : D.verify=true)
    (hn : Normalized o) (ho : ¬Inner o) (hf : o.far ≤ R^2) (he : View D T .three o z)
    (hw : Three.Fits w o) (hc : verify A D.depth .three P w=true)
    (hx : attached true P w=true) : Thick (positive o) := by
  induction P generalizing w with
  | stop x y =>
    simp only [verify,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hc
    have hp := narrow_fit hn hf hw hc.1
    rcases hc.2 with (e|e)|e
    · exact False.elim (e.not_ge (Int.cast_le (R:=ℝ) |>.mp (hp.1.trans hp.2.2.1)))
    · exact False.elim (e.not_ge (Int.cast_le (R:=ℝ) |>.mp (hp.2.1.trans hp.2.2.2)))
    · exact False.elim (tooSmall_false hp ho e)
  | price x y l h =>
    simp only [verify,Bool.and_eq_true] at hc
    simp only [attached,Bool.or_eq_true,decide_eq_true_eq] at hx
    have hp := narrow_fit hn hf hw hc.1.1.1
    have h₁ := lower ha hd hn ho he hp hc.1.2
    have h₂ := upper ha hd hn ho he hp hc.2
    rcases hx with hx|hx
    · have hm := mul_lt_mul_of_pos_right (Int.cast_lt (R:=ℝ) |>.mpr hx) turnUnit_pos
      exact False.elim (hm.not_ge (h₁.trans h₂))
    · exact extra3 hp hx
  | cut x y v k _ _ l r =>
    simp only [verify,attached,Bool.and_eq_true] at hc hx
    rcases half_fit (narrow_fit hn hf hw hc.1.1) v k with h|h
    · exact l h hc.1.2 hx.1
    · exact r h hc.2 hx.2

theorem dense2 (ha : A.valid D T=true) (hd : D.verify=true)
    (hn : Normalized (mirror o)) (ho : ¬Inner (mirror o)) (hf : (mirror o).far ≤ R^2)
    (he : EndView D T (mirror o) (-z+tick 16480) false)
    (hw : Three.Fits w (mirror o)) (hc : Rim.verify A D.depth false P w=true)
    (hx : attached false P w=true) : First o z := by
  induction P generalizing w with
  | stop x y =>
    simp only [Rim.verify,Bool.and_eq_true,decide_eq_true_eq] at hc
    have hp := narrow_fit hn hf hw hc.1
    rcases hc.2 with e|e
    · exact False.elim (e.not_ge (Int.cast_le (R:=ℝ) |>.mp (hp.1.trans hp.2.2.1)))
    · exact False.elim (e.not_ge (Int.cast_le (R:=ℝ) |>.mp (hp.2.1.trans hp.2.2.2)))
  | price x y l h =>
    simp only [Rim.verify,Bool.and_eq_true] at hc
    simp only [attached,Bool.or_eq_true,decide_eq_true_eq] at hx
    have hp := narrow_fit hn hf hw hc.1.1.1
    have h₁ := Rim.lower ha hd hn ho he hp hc.1.2
    have h₂ := Rim.upper ha hd hn ho he hp hc.2
    rcases hx with hx|hx
    · have hm := mul_lt_mul_of_pos_right (Int.cast_lt (R:=ℝ) |>.mpr hx) turnUnit_pos
      exact False.elim (hm.not_ge (h₁.trans h₂))
    · exact extra2 hp h₁ h₂ hx
  | cut x y v k _ _ l r =>
    simp only [Rim.verify,attached,Bool.and_eq_true] at hc hx
    rcases half_fit (narrow_fit hn hf hw hc.1.1) v k with h|h
    · exact l h hc.1.2 hx.1
    · exact r h hc.2 hx.2

end
end ElevenPilot.Pressure.Rim.Track
