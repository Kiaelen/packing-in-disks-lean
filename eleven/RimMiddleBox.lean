module
public import RimChart
@[expose] public section

/-!
# Projected strips for outer squares three, four, and six

All three strips use the same angular origin. For the third square only,
we choose the frame making both coordinates positive. The slope is stated
in units of π/(180·1024) per unit length.
-/
namespace ElevenPilot.Pressure.Rim.Track
open Real Twelve Twelve.Three StarterPanel Ledger
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

structure Limits where
  x : ℤ
  y : ℤ
  Y : ℤ
  l : ℤ
  h : ℤ
  a : ℤ
  b : ℤ
  slope : ℤ

def fence : Point → Limits
  | .six => ⟨88,-70,28,45056,91136,53248,59392,47104⟩
  | .three => ⟨62,35,141,-139264,-90112,-77824,-70656,44032⟩
  | .four => ⟨88,-46,37,-48128,-8192,-32768,-27648,44032⟩

def tooSmall (w : Cell) : Bool :=
  decide (max (w.a^2) (w.c^2)+max (w.b^2) (w.d^2) < 100000^2)

def fitsLevel (v : Limits) (w : Cell) (l h : ℤ) : Bool :=
  decide (1000*v.x ≤ w.a ∧ 1000*v.y ≤ w.b ∧ w.d ≤ 1000*v.Y ∧ v.l ≤ l ∧ h ≤ v.h ∧
    0 ≤ v.slope ∧ v.a*100000 ≤ l*100000+v.slope*w.b ∧ h*100000+v.slope*w.d ≤ v.b*100000)

def accepted (p : Point) (w : Cell) (l h : ℤ) : Bool :=
  match p with
  | .three =>
    (decide (0 ≤ w.b) && fitsLevel (fence p) w l h) ||
    (decide (w.d < 0) && fitsLevel (fence p) w.turn (l-92160) (h-92160))
  | _ => fitsLevel (fence p) w l h

def verify (A : ArrayRates) (d : ℕ) (p : Point) : Tree → Cell → Bool
  | .stop x y,w =>
    let v := narrow w x y
    admissible w x y && (decide (v.c < v.a ∨ v.d < v.b) || tooSmall v)
  | .price x y l h,w =>
    let v := narrow w x y
    admissible w x y && (decide (h < l) || accepted p v l h) &&
    ray A v (.left true) l d 1 && ray A (reflect v) .right (-16480-h) d 1
  | .cut x y vertical k a b,w =>
    let v := narrow w x y
    admissible w x y && verify A d p a (halfCell v vertical false k) &&
      verify A d p b (halfCell v vertical true k)

noncomputable section

structure Region (v : Limits) (o : Square) (z : ℝ) : Prop where
  x : (v.x:ℝ)/100 ≤ o.a
  y : (v.y:ℝ)/100 ≤ o.b
  Y : o.b ≤ (v.Y:ℝ)/100
  low : tick v.l ≤ o.θ-z
  high : o.θ-z ≤ tick v.h
  lower : tick v.a ≤ o.θ-z+tick v.slope*o.b
  upper : o.θ-z+tick v.slope*o.b ≤ tick v.b

def positive (o : Square) : Square := if o.b < 0 then Three.turn o else o

def adjust (p : Point) (o : Square) : Square := match p with
  | .three => positive o
  | _ => o

variable {D T : Ledger} {A : ArrayRates} {P : Tree} {p : Point} {z : ℝ}
    {o : Square} {x y l h : ℤ} {w : Cell} {v : Limits}

theorem tooSmall_false (hw : Three.Fits w o) (ho : ¬Inner o) (hc : tooSmall w=true) : False := by
  rw [tooSmall,decide_eq_true_eq] at hc
  have h := Int.cast_lt (R:=ℝ) |>.mpr hc
  push_cast at h
  have bound {a b x : ℝ} (hl : a ≤ x) (hu : x ≤ b) : x^2 ≤ max (a^2) (b^2) := by
    rcases le_total x 0 with hx|hx
    · exact le_max_of_le_left (by nlinarith only [hl,hx])
    · exact le_max_of_le_right (pow_le_pow_left₀ hx hu 2)
  have hn : 1 ≤ o.a^2+o.b^2 := not_lt.mp ho
  linarith only [hn,h,bound hw.1 hw.2.2.1,bound hw.2.1 hw.2.2.2]

theorem fits_sound (hw : Three.Fits w o) (hl : tick l ≤ o.θ-z) (hu : o.θ-z ≤ tick h)
    (hc : fitsLevel v w l h=true) : Region v o z := by
  rw [fitsLevel,decide_eq_true_eq] at hc
  obtain ⟨a,b,c,d,e,f,g,j⟩ := hc
  have ha := Int.cast_le (R:=ℝ) |>.mpr a
  have hb := Int.cast_le (R:=ℝ) |>.mpr b
  have hh := Int.cast_le (R:=ℝ) |>.mpr c
  have hm := Int.cast_le (R:=ℝ) |>.mpr g
  have hn := Int.cast_le (R:=ℝ) |>.mpr j
  push_cast at ha hb hh hm hn
  refine ⟨by linarith only [ha,hw.1],by linarith only [hb,hw.2.1],
    by linarith only [hh,hw.2.2.2],(tick_mono d).trans hl,hu.trans (tick_mono e),?_,?_⟩
  · have a₀ := mul_le_mul_of_nonneg_left hw.2.1 (Int.cast_nonneg (R:=ℝ) f)
    unfold tick at hl ⊢
    linarith only [hl,mul_le_mul_of_nonneg_right a₀ turnUnit_pos.le,
      mul_le_mul_of_nonneg_right hm turnUnit_pos.le]
  · have a₀ := mul_le_mul_of_nonneg_left hw.2.2.2 (Int.cast_nonneg (R:=ℝ) f)
    unfold tick at hu ⊢
    linarith only [hu,mul_le_mul_of_nonneg_right a₀ turnUnit_pos.le,
      mul_le_mul_of_nonneg_right hn turnUnit_pos.le]

theorem accept_sound (hw : Three.Fits w o) (hl : tick l ≤ o.θ-z) (hu : o.θ-z ≤ tick h)
    (hc : accepted p w l h=true) : Region (fence p) (adjust p o) z := by
  cases p with
  | six => exact fits_sound hw hl hu hc
  | four => exact fits_sound hw hl hu hc
  | three =>
    simp only [accepted,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
    simp only [adjust,positive]
    rcases hc with ⟨hx,hx'⟩|⟨hx,hx'⟩
    · have hh : 0 ≤ o.b := by
        linarith only [hw.2.1,Int.cast_nonneg (R:=ℝ) hx]
      rw [ite_eq_right (not_lt.mpr hh)]
      exact fits_sound hw hl hu hx'
    · have hh : o.b < 0 := by
        linarith only [hw.2.2.2,(show (w.d:ℝ) < 0 by exact_mod_cast hx)]
      rw [ite_eq_left hh]
      apply fits_sound hw.turn _ _ hx'
      · norm_num [tick,turnUnit,Three.turn] at hl ⊢
        linarith only [hl]
      · norm_num [tick,turnUnit,Three.turn] at hu ⊢
        linarith only [hu]

theorem verify_sound (ha : recorded A D T p=true) (hd : D.verify=true)
    (hn : Normalized o) (ho : ¬Inner o) (hf : o.far ≤ R^2) (he : View D T p o z)
    (hw : Three.Fits w o) (hc : verify A D.depth p P w=true) :
    Region (fence p) (adjust p o) z := by
  induction P generalizing w with
  | stop x y =>
    simp only [verify,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hc
    have hp := narrow_fit hn hf hw hc.1
    rcases hc.2 with (e|e)|e
    · exact False.elim (e.not_ge (Int.cast_le (R:=ℝ) |>.mp (hp.1.trans hp.2.2.1)))
    · exact False.elim (e.not_ge (Int.cast_le (R:=ℝ) |>.mp (hp.2.1.trans hp.2.2.2)))
    · exact False.elim (tooSmall_false hp ho e)
  | price x y l h =>
    simp only [verify,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨⟨g,a⟩,b⟩,c⟩ := hc
    have hp := narrow_fit hn hf hw g
    have h₁ := lower ha hd hn ho he hp b
    have h₂ := upper ha hd hn ho he hp c
    rcases a with h|h
    · have hm := mul_lt_mul_of_pos_right (Int.cast_lt (R:=ℝ) |>.mpr h) turnUnit_pos
      exact False.elim (hm.not_ge (h₁.trans h₂))
    · exact accept_sound hp h₁ h₂ h
  | cut x y v k _ _ l r =>
    simp only [verify,Bool.and_eq_true] at hc
    rcases half_fit (narrow_fit hn hf hw hc.1.1) v k with h|h
    · exact l h hc.1.2
    · exact r h hc.2

end
end ElevenPilot.Pressure.Rim.Track
