module
public import PulseFunding
@[expose] public section

/-!
## Exclusion outside the strip

Each branch divides one of the three real intervals by a closed cut.
The certificate chooses when and where to branch. Its only terminal
rules are the triangular center constraint, the separating-axis test
and the three exact quadratic comparisons.
-/
namespace ElevenPilot.Badge.Pulse
open Real Twelve Twelve.Three Pressure
set_option maxHeartbeats 2800000
set_option maxRecDepth 4096

namespace Span

def mid (a : Span) := (a.lo+a.hi)/2
def left (a : Span) : Span := ⟨a.lo,a.mid⟩
def right (a : Span) : Span := ⟨a.mid,a.hi⟩
def trim (a b : Span) : Span := ⟨a.lo,min a.hi (75000-b.lo)⟩

variable {a b : Span} {x y : ℝ}

theorem Has.split (h : a.Has x) : a.left.Has x ∨ a.right.Has x := by
  rcases le_total x (a.mid:ℝ) with hl|hl
  · exact .inl ⟨h.1,hl⟩
  · exact .inr ⟨hl,h.2⟩

theorem Angle.split (h : a.Angle x) : a.left.Angle x ∨ a.right.Angle x := by
  rcases le_total x ((a.mid:ℝ)*unit) with hl|hl
  · exact .inl ⟨h.1,hl⟩
  · exact .inr ⟨hl,h.2⟩

theorem Has.trim (ha : a.Has (100000*x)) (hb : b.Has (100000*y)) (hm : x+y ≤ 3/4) :
    (a.trim b).Has (100000*x) := by
  refine ⟨ha.1,?_⟩
  simp only [Span.trim,Int.cast_min,Int.cast_sub,Int.cast_ofNat]
  exact le_min ha.2 (by linarith only [hb.1,hm])

end Span

def checkTree (w : Cell) (i : ℤ) (page : ℕ → ℕ) :
    ℕ → ℕ → Span → Span → Span → Bool
  | 0, _, _, _, _ => false
  | d+1, j, a, b, t =>
    let z := page j
    let x := a.trim b
    let y := b.trim a
    let k := z/4
    if z = 0 then decide (75000 < a.lo+b.lo)
    else if z = 2 then blocked w x y t
    else if z%4 = 3 then paid x y t i k
    else if z%4 = 0 then
      checkTree w i page d k x y t.left && checkTree w i page d (k+1) x y t.right
    else if z%4 = 1 then
      checkTree w i page d k x.left y t && checkTree w i page d (k+1) x.right y t
    else
      checkTree w i page d k x y.left t && checkTree w i page d (k+1) x y.right t

variable {w : Cell} {i : ℤ} {page : ℕ → ℕ}
    {X Y p r v A B e f : ℝ} {a b t : Span} {d j : ℕ}

theorem checkTree_sound (s : Scene X Y p r v A B e f) (hv : -(14/10) ≤ v)
    (hp : Span.Has ⟨w.a,w.c⟩ (100000*p)) (hr : Span.Has ⟨w.b,w.d⟩ (100000*r))
    (hh : tick i ≤ gain e B v)
    (ha : a.Has (100000*X)) (hb : b.Has (100000*Y)) (ht : t.Angle v)
    (h : checkTree w i page d j a b t = true) : False := by
  induction d generalizing j a b t with
  | zero => simp only [checkTree,Bool.false_eq_true] at h
  | succ d ih =>
    have hx := ha.trim hb s.top
    have hy := hb.trim ha (by linarith only [s.top])
    rw [checkTree] at h
    dsimp only at h
    split at h
    · rw [decide_eq_true_eq] at h
      have hm : (75000:ℝ) < a.lo+b.lo := by exact_mod_cast h
      linarith only [hm,ha.1,hb.1,s.top]
    split at h
    · exact blocked_sound s.toView hv hp hr hx hy ht h
    split at h
    · exact paid_sound s hh hx hy ht h
    split at h
    · rw [Bool.and_eq_true] at h
      rcases ht.split with h₀|h₀
      · exact ih hx hy h₀ h.1
      · exact ih hx hy h₀ h.2
    split at h
    · rw [Bool.and_eq_true] at h
      rcases hx.split with h₀|h₀
      · exact ih h₀ hy ht h.1
      · exact ih h₀ hy ht h.2
    · rw [Bool.and_eq_true] at h
      rcases hy.split with h₀|h₀
      · exact ih hx h₀ ht h.1
      · exact ih hx h₀ ht h.2

def costIndex (d : Bill) (depth order j : ℕ) :=
  d.quote j+8240-max (d.code j) (d.ceiling 30000 depth order)

def simpleTree (d : Bill) (depth order j : ℕ) (w : Cell) (page : ℕ → ℕ) : Bool :=
  let i := costIndex d depth order j
  decide (j < d.n ∧ -45469 ≤ i) &&
    checkTree w i page 44 0 ⟨50000,65701⟩ ⟨-20000,25000⟩ ⟨-2600,2400⟩

theorem Clear.tree {C : Court} {n m depth order : ℕ} {trace : ℕ → ℕ}
    (ha : C.audit w n m trace = true)
    (hs : simpleTree (C.bill n m) depth order j w page = true) : Clear C w := by
  intro q t u b c h hv hw
  have hd := Court.audit_sound hv h hw ha
  let d := C.bill n m
  let k := costIndex d depth order j
  change (decide (j < d.n ∧ -45469 ≤ k) &&
    checkTree w k page 44 0 ⟨50000,65701⟩ ⟨-20000,25000⟩ ⟨-2600,2400⟩) = true at hs
  rw [Bool.and_eq_true,decide_eq_true_eq] at hs
  have he : d.accepts 30000 depth order j k k = true := by
    unfold Bill.accepts
    exact decide_eq_true ⟨hs.1.1,by unfold k costIndex;omega,by unfold k costIndex;omega⟩
  have hb : 3/10 ≤ B h := h.axial.b
  have hz := hd.simple (by push_cast;linarith only [hb]) he
  have hh : tick k ≤ gain (eps h) (B h) (-theta h) := by
    unfold gain
    unfold W at hz
    linarith only [hz]
  have hm : -(775/1000) ≤ tick k := by
    apply le_trans _ (tick_mono hs.1.2)
    unfold tick turnUnit
    push_cast
    linarith only [pi_lt_d20]
  have s := scene h
  have hl : -(14/10) ≤ -theta h := by linarith only [hm,hh,s.global]
  refine checkTree_sound s hl ⟨hw.1,hw.2.2.1⟩ ⟨hw.2.1,hw.2.2.2⟩ hh ?_ ?_ ?_ hs.2
  · norm_num only [Span.Has,Int.cast_ofNat]
    constructor <;>linarith only [s.x,s.hi]
  · norm_num only [Span.Has,Int.cast_ofNat,Int.cast_neg]
    constructor <;>linarith only [s.y,s.Ytop]
  · norm_num only [Span.Angle,Int.cast_ofNat,Int.cast_neg,unit]
    constructor <;>linarith only [hl,s.angle_le,pi_gt_d20]

end ElevenPilot.Badge.Pulse
