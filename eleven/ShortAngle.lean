module
public import ShortSlope
public import ElevenOuterGap

@[expose] public section

/-! ## Polar-angle bounds from the vertices of a cell -/
namespace ElevenPilot.Short
open Twelve Real ElevenOuter
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def checkSlope (Q : Quad) (f : Bool) (k : ℤ) : Bool :=
  decide (k≤ -1440) ||
    decide (k≤1440 ∧ Q.peak (fun v => -Chord.height (sign f*v.y) (-v.x) k) ≤ 0)

structure Site where
  body : Quad
  first : ℤ
  last : ℤ
  arrive : Price
  leave : Price

def Site.left (P : Site) : Stamp := ⟨P.body,P.leave⟩
def Site.right (P : Site) : Stamp := ⟨P.body,P.arrive⟩
def Site.check (P : Site) :=
  checkSlope P.body false P.first && checkSlope P.body true (-P.last)

def Site.Holds (P : Site) (q : Square) : Prop :=
  Enclosed P.body q ∧ degrees P.first ≤ beta q.a q.b ∧ beta q.a q.b ≤ degrees P.last

theorem slope_sound {Q : Quad} {f : Bool} {k : ℤ} {q : Square}
    (hn : Normalized q) (hw : Enclosed Q q) (ok : checkSlope Q f k=true) :
    degrees k ≤ beta q.a ((sign f:ℝ)*q.b) := by
  let o := if f then mirror q else q
  have h₁ : Normalized o := by
    unfold o
    split
    · exact norm_mirror hn
    · exact hn
  have h₂ : o.a=q.a ∧ o.b=(sign f:ℝ)*q.b := by cases f <;> simp [o,mirror,sign]
  rw [←h₂.1,←h₂.2]
  simp only [checkSlope,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with h|⟨h,h'⟩
  · have hl := degrees_mono h
    rw [degrees_neg,eighth] at hl
    exact hl.trans (beta_limit h₁).1
  by_cases hl : k≤ -1440
  · have hx := degrees_mono hl
    rw [degrees_neg,eighth] at hx
    exact hx.trans (beta_limit h₁).1
  have ht : |degrees k| < π/2 := by
    have a := degrees_mono h
    have b := degrees_mono (le_of_not_ge hl)
    rw [degrees_neg,eighth] at b
    rw [eighth] at a
    exact abs_lt.mpr ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  apply beta_le_test h₁ ht
  have hr := Quad.Fits.bound hw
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
  rw [h₂.1,h₂.2]
  unfold localX localY at hz
  linarith only [hz]

theorem holds {q : Square} {P : Site} (hn : Normalized q)
    (hw : Enclosed P.body q) (ok : P.check = true) : P.Holds q := by
  rw [Site.check,Bool.and_eq_true] at ok
  have a := slope_sound hn hw ok.1
  have b := slope_sound hn hw ok.2
  simp [sign] at a
  simp [sign,beta_neg,degrees_neg] at b
  exact ⟨hw,a,b⟩

theorem outer_tick {q o : Square} {P Q : Site} (hp : P.Holds q) (hq : Q.Holds o)
    (hn : Normalized q) (hm : Normalized o) (hq' : ¬Inner q) (ho' : ¬Inner o)
    (sep : ∀ z, q.inside z → ¬o.inside z) (ord : direction q ≤ direction o) :
    degrees (P.first-Q.last+1198) ≤ o.θ-q.θ := by
  have e := outer_gap_strong hn hm hq' ho' sep ord
  rw [degrees_add,degrees_sub]
  have w : degrees 1198 ≤ 37444*π/(1000*180) := by unfold degrees Three.unit;push_cast;linarith [pi_pos]
  unfold direction at e
  linarith only [e,w,hp.2.1,hq.2.2]

theorem broad {q : Square} (hn : Normalized q) : wide q := by
  have h : |q.a|≤2 := by
    rw [abs_of_pos hn.large]
    nlinarith [hn.wall,sq_nonneg (|q.b|+1/2)]
  have k := hn.folded.trans ((le_abs_self _).trans h)
  unfold wide localX localY
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1000000)]
  exact ⟨by linarith only [h],by linarith only [k]⟩

end
end ElevenPilot.Short
