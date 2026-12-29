module
public import RimEntry
@[expose] public section

/-! ## Fifth-square data tests for the positive middle sign -/
namespace ElevenPilot.Clearing.Fifth
open Real Twelve Twelve.Three Pressure Pressure.Rim StarterPanel Ledger
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def value (D : Ledger) (i : ℕ) (b : Bool) :=
  if b then (D.leaf i).g else (D.leaf i).f

def reverse (D T : Ledger) (i : ℕ) (b : Bool) :=
  if b then (D.leaf (D.frame.rev i)).g else (T.leaf (D.frame.rev i)).e

def active (D T : Ledger) (i : ℕ) (b : Bool) :=
  decide ((b=true → (D.leaf i).neg ≤ 0) ∧ value D i b+reverse D T i b+joint D i ≤ 167840)

def side (b : Bool) : Side := if b then .left true else .right

def lane (v : Rim.Rates) (D T : Ledger) (i : ℕ) (b : Bool) :=
  !active D T i b || decide (-100000000 ≤ v.lo ∧ v.get (side b) ≤ value D i b+(T.hint i).plus)

def check (A : ArrayRates) (D T : Ledger) (i : ℕ) :=
  let v := A.leaf D i
  decide (v.lo ≤ (D.leaf i).lo) && Rebate.down (D.leaf i).neg (T.hint i).plus &&
  lane v D T i true && lane v D T i false

def recorded (A : ArrayRates) (D T : Ledger) :=
  each D.n (check A D T) && A.nested D

def rise (w : Cell) : Cell := ⟨w.b,-w.c,w.d,-w.a⟩

def limits : Track.Limits := ⟨64,-140,-72,45056,76800,8192,13312,46080⟩

def test (w : Cell) (l h : ℤ) :=
  Track.fitsLevel limits w l h && Track.outside w 145 &&
  decide (w.c ≤ 134000 ∧ 202000 ≤ w.a-w.d)

def accept (w : Cell) (l h : ℤ) :=
  (decide (w.d ≤ 0) && test w l h) ||
    (decide (0 < w.b) && test (rise w) (l+92160) (h+92160))

def verify (A : ArrayRates) (d : ℕ) : Tree → Cell → Bool
  | .stop x y,w =>
    let v := narrow w x y
    admissible w x y && (decide (v.c < v.a ∨ v.d < v.b) || Track.tooSmall v)
  | .price x y l h,w =>
    let v := narrow w x y
    admissible w x y && (decide (h < l) || accept v l h) &&
    ray A v (.left true) l d 1 && ray A (reflect v) .right (-16480-h) d 1
  | .cut x y vertical k a b,w =>
    let v := narrow w x y
    admissible w x y && verify A d a (halfCell v vertical false k) &&
      verify A d b (halfCell v vertical true k)

noncomputable section
variable {D T : Ledger} {A : ArrayRates} {i : ℕ} {k : Bool} {q t o : Square}
    {a r s w z : ℝ} {c : Cell} {x y l h : ℤ} {P : Tree}

theorem test_sound (hw : Three.Fits c o) (hl : tick l ≤ o.θ-z) (hu : o.θ-z ≤ tick h)
    (hc : test c l h=true) : FifthBand o z := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨ax,ay,aY,lo,hi,d,e⟩ := Track.fits_sound hw hl hu hc.1.1
  have hn := Track.outside_sound hw hc.1.2
  have hh := Int.cast_le (R:=ℝ) |>.mpr hc.2.1
  have ht := Int.cast_le (R:=ℝ) |>.mpr hc.2.2
  push_cast at hh ht
  norm_num [limits] at ax ay aY lo hi hn
  exact ⟨by linarith only [ax],by linarith only [hh,hw.2.2.1],by linarith only [ay],
    by linarith only [aY],by linarith only [ht,hw.1,hw.2.2.2],by linarith only [hn],
    lo,by linarith only [hi],d,e⟩

theorem accept_sound (hw : Three.Fits c o) (hl : tick l ≤ o.θ-z) (hu : o.θ-z ≤ tick h)
    (hc : accept c l h=true) : FifthBand (Seam.fifth o) z := by
  simp only [accept,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
  rcases hc with ⟨h₀,h₁⟩|⟨h₀,h₁⟩
  · have ht : o.b ≤ 0 := by linarith only [hw.2.2.2,Int.cast_nonpos (R:=ℝ) |>.mpr h₀]
    rw [show Seam.fifth o=o by simp only [Seam.fifth,Seam.face,ht,↓reduceIte,neg_neg]]
    exact test_sound hw hl hu h₁
  · have ht : 0 < o.b := by linarith only [hw.2.1,Int.cast_pos (R:=ℝ) |>.mpr h₀]
    simp only [Seam.fifth,Seam.face,not_le.mpr ht,↓reduceIte]
    apply test_sound _ _ _ h₁
    · simp only [Three.Fits,rise,Int.cast_neg,mul_neg,neg_le_neg_iff]
      exact ⟨hw.2.1,hw.2.2.1,hw.2.2.2,hw.1⟩
    · norm_num [tick,turnUnit] at hl ⊢; linarith only [hl]
    · norm_num [tick,turnUnit] at hu ⊢; linarith only [hu]

structure View (A : ArrayRates) (D : Ledger) (o : Square) (z : ℝ) : Prop where
  left : ∃ i a t, i < D.n ∧ Incoming o a t ∧ -1 ≤ t ∧
    Rim.Fits (A.leaf D i) (.left true) t (a-z)
  right : ∃ i a t, i < D.n ∧ Incoming (mirror o) a t ∧ -1 ≤ t ∧
    Rim.Fits (A.leaf D i) .right t (a-(-z+tick 16480))

theorem verify_sound (ha : recorded A D T=true)
    (hn : Normalized o) (ho : ¬Inner o) (hf : o.far ≤ R^2) (he : View A D o z)
    (hw : Three.Fits c o) (hc : verify A D.depth P c=true) :
    FifthBand (Seam.fifth o) z := by
  have nested : A.nested D=true := (Bool.and_eq_true_iff.mp ha).2
  induction P generalizing c with
  | stop x y =>
    simp only [verify,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hc
    have hp := narrow_fit hn hf hw hc.1
    rcases hc.2 with (e|e)|e
    · exact False.elim (e.not_ge (Int.cast_le (R:=ℝ) |>.mp (hp.1.trans hp.2.2.1)))
    · exact False.elim (e.not_ge (Int.cast_le (R:=ℝ) |>.mp (hp.2.1.trans hp.2.2.2)))
    · exact False.elim (Track.tooSmall_false hp ho e)
  | price x y l h =>
    simp only [verify,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨⟨g,d⟩,b⟩,e⟩ := hc
    have hp := narrow_fit hn hf hw g
    obtain ⟨i,a,t,hi,ha,ht,hl⟩ := he.left
    have h₁ := ray_ok nested hp ha (Rim.angle_limit hn ho ha ht) hl
      (by decide) (from_root hi) (by omega) b
    obtain ⟨j,v,r,hj,hv,hr,hu⟩ := he.right
    have ho' : ¬Inner (mirror o) := by simpa [mirror,Inner,d2] using ho
    have h₂ : o.θ-z ≤ tick h := by
      have hh := ray_ok nested (fits_mirror hp) hv (Rim.angle_limit (norm_mirror hn) ho' hv hr)
        hu (by decide) (from_root hj) (by omega) e
      simp only [mirror,tick,Int.cast_sub,Int.cast_neg] at hh ⊢
      linarith only [hh]
    rcases d with h|h
    · have hm := mul_lt_mul_of_pos_right (Int.cast_lt (R:=ℝ) |>.mpr h) turnUnit_pos
      exact False.elim (hm.not_ge (h₁.trans h₂))
    · exact accept_sound hp h₁ h₂ h
  | cut x y v k _ _ l r =>
    simp only [verify,Bool.and_eq_true] at hc
    rcases half_fit (narrow_fit hn hf hw hc.1.1) v k with h|h
    · exact l h hc.1.2
    · exact r h hc.2

end
end ElevenPilot.Clearing.Fifth
