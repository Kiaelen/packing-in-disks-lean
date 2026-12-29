module
public import ShortPath
public import TurnHalf
public import PressureGap
@[expose] public section

/-! ## A regular cross-section and its closed exceptional set -/
namespace ElevenPilot.Short
open Real Twelve Twelve.Three Mesh Pressure
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

def mode (w : Cell) : Bool := decide (w.b < 0)

def spot (w : Cell) : Cell := if mode w then w.turn else w

def good (w : Cell) : Bool :=
  let v := spot w
  decide (20000 ≤ v.a ∧ 9000 ≤ v.b ∧
    (75000 ≤ v.a+v.b ∨ 30000 ≤ v.a ∧ 30000 ≤ v.b ∧ 587000 ≤ 7*v.a+10*v.b))

def cap (w : Cell) : Bool :=
  let v := spot w
  decide (20000 ≤ v.a ∨ v.c+v.d ≤ 75000)

def signed (w : Cell) : Bool := decide (0 ≤ w.b ∨ w.d ≤ 0)

def axisTicks (w : Cell) : ℤ := if mode w then 92160 else 0

def sparse (w : Cell) : Bool := decide ((spot w).c < 20000 ∨ (spot w).d < 9000)

def aligned (w v : Cell) (a : Limits) : Bool :=
  let e := axisTicks w + axisTicks v - 184320
  decide (-46080 ≤ a.l+e ∧ a.u+e ≤ 46080) || sparse w || sparse v

noncomputable section
variable {q t u : Square} {w v : Cell}

def Orient (w : Cell) (q : Square) := face q (mode w)
def Ready (w : Cell) (q : Square) := Tight (Orient w q)

theorem spot_fit (h : Fits w q) : Fits (spot w) (Orient w q) := by
  unfold Orient spot face
  split
  · exact h.turn
  · exact h

theorem sum_orient (h : Fits w q) (hs : signed w=true) :
    (Orient w q).a+(Orient w q).b=q.a+|q.b| := by
  simp only [Orient,face,mode,decide_eq_true_eq]
  rw [signed,decide_eq_true_eq] at hs
  split
  · next hn =>
    have hd := hs.resolve_left (not_le.mpr hn)
    have hu := Int.cast_nonpos (R:=ℝ) |>.mpr hd
    rw [abs_of_nonpos (show q.b ≤ 0 by linarith only [h.2.2.2,hu])]
    simp only [Three.turn,add_comm]
  · next hp =>
    have hl := Int.cast_nonneg (R:=ℝ) (le_of_not_gt hp)
    rw [abs_of_nonneg (show 0 ≤ q.b by linarith only [h.2.1,hl])]

private theorem orient_high (h : InnerBounds q) :
    (Orient w q).a ≤ 658/1000 ∧ (Orient w q).b ≤ 658/1000 := by
  unfold Orient face
  have hu := abs_lt.mp h.height
  split <;> constructor <;> (try simp only [Three.turn]) <;> linarith only [h.high,hu.1,hu.2]

theorem ready_of (h : InnerBounds q) (hw : Fits w q) (hs : signed w=true)
    (hx : 1/5 ≤ (Orient w q).a) (hy : 9/100 ≤ (Orient w q).b)
    (hk : 3/4 ≤ (Orient w q).a+(Orient w q).b ∨
      3/10 ≤ (Orient w q).a ∧ 3/10 ≤ (Orient w q).b ∧
      587/1000 ≤ 7/10*(Orient w q).a+(Orient w q).b) : Ready w q := by
  obtain ⟨hX,hY⟩ := orient_high (w:=w) h
  have hi := sum_orient hw hs
  refine ⟨⟨hx,hy,hX,hY,hk.imp_right (fun hc => ⟨hc.1,hc.2.1⟩)⟩,?_,hi.le.trans h.roof.le,?_⟩
  · rcases hk with g|⟨g,_,h'⟩
    · exact .inl (by linarith only [g])
    · exact .inr ⟨by linarith only [g,h'],g⟩
  · rcases hk with g|⟨_,_,h'⟩
    · exact retreat g
    · exact diagonal h'

theorem ready_of_good (h : InnerBounds q) (hw : Fits w q) (hs : signed w=true)
    (hg : good w=true) : Ready w q := by
  simp only [good,decide_eq_true_eq] at hg
  obtain ⟨a,b,c⟩ := hg
  have hl := (spot_fit hw).1
  have hr := (spot_fit hw).2.1
  have h₁ := Int.cast_le (R:=ℝ) |>.mpr a
  have h₂ := Int.cast_le (R:=ℝ) |>.mpr b
  push_cast at h₁ h₂
  refine ready_of h hw hs (by linarith only [hl,h₁]) (by linarith only [hr,h₂]) ?_
  rcases c with e|⟨e,f,g⟩
  · have he := Int.cast_le (R:=ℝ) |>.mpr e
    push_cast at he
    exact .inl (by linarith only [hl,hr,he])
  · have he := Int.cast_le (R:=ℝ) |>.mpr e
    have hf := Int.cast_le (R:=ℝ) |>.mpr f
    have hh := Int.cast_le (R:=ℝ) |>.mpr g
    push_cast at he hf hh
    exact .inr ⟨by linarith only [hl,he],by linarith only [hr,hf],by linarith only [hl,hr,hh]⟩

structure Poor (q : Square) : Prop where
  roof : q.a+|q.b| ≤ 3/4
  pos : 3/10 ≤ q.b → 7/10*q.a+q.b ≤ 587/1000
  neg : q.b ≤ -3/10 → q.a-7/10*q.b ≤ 587/1000

theorem poor_of (h : InnerBounds q) (hw : Fits w q) (hs : signed w=true)
    (hc : cap w=true) (hn : ¬ Ready w q) : Poor q := by
  have hi := sum_orient hw hs
  obtain ⟨hX,hY⟩ := orient_high (w:=w) h
  have hm : 3/10 ≤ (Orient w q).a → 3/10 ≤ (Orient w q).b →
      7/10*(Orient w q).a+(Orient w q).b ≤ 587/1000 := by
    intro a b
    by_contra! g
    exact hn (ready_of h hw hs (by linarith only [a]) (by linarith only [b]) (.inr ⟨a,b,g.le⟩))
  constructor
  · rw [←hi]
    simp only [cap,decide_eq_true_eq] at hc
    obtain ⟨a,_,c,d⟩ := spot_fit hw
    rcases hc with e|e
    · have he := Int.cast_le (R:=ℝ) |>.mpr e
      push_cast at he
      by_contra! g
      exact hn (ready_of h hw hs (by linarith only [a,he]) (by linarith only [hX,g]) (.inl g.le))
    · have he := Int.cast_le (R:=ℝ) |>.mpr e
      push_cast at he
      linarith only [c,d,he]
  · intro g
    have hb : mode w = false := by
      unfold mode
      rw [decide_eq_false_iff_not]
      intro e
      rw [signed,decide_eq_true_eq] at hs
      have he := Int.cast_nonpos (R:=ℝ) |>.mpr (hs.resolve_left (not_le.mpr e))
      linarith only [g,hw.2.2.2,he]
    simp only [Orient,face,hb,Bool.false_eq_true,↓reduceIte] at hm
    exact hm (by linarith only [h.low]) g
  · intro g
    have hb : mode w = true := by
      rw [mode,decide_eq_true_eq]
      by_contra! e
      have he := Int.cast_nonneg (R:=ℝ) e
      linarith only [g,hw.2.1,he]
    simp only [Orient,face,hb,↓reduceIte,Three.turn] at hm
    linarith only [hm (by linarith only [g]) (by linarith only [h.low])]

theorem dense_of_ready (hw : Fits w q) (h : Ready w q) : sparse w ≠ true := by
  intro e
  rw [sparse,decide_eq_true_eq] at e
  have hc := spot_fit hw
  rcases e with h'|h'
  · have he := Int.cast_lt (R:=ℝ) |>.mpr h'
    push_cast at he
    linarith only [hc.2.2.1,he,h.x]
  · have he := Int.cast_lt (R:=ℝ) |>.mpr h'
    push_cast at he
    linarith only [hc.2.2.2,he,h.y]

theorem add_axis (w : Cell) : (axisTicks w:ℝ)*turnUnit=axis (mode w) := by
  unfold axisTicks axis
  split
  · exact TurnJump.quarter
  · simp

theorem angle_of_aligned {a : Limits} {δ : ℝ}
    (hw : Fits w q) (hv : Fits v t) (hq : Ready w q) (ht : Ready v t)
    (ha : a.holds δ) (he : aligned w v a = true) :
    |δ+axis (mode w)+axis (mode v)-π| ≤ π/4 := by
  simp only [aligned,Bool.or_eq_true,decide_eq_true_eq] at he
  obtain ⟨a,b⟩ := (he.resolve_right (dense_of_ready hv ht)).resolve_right (dense_of_ready hw hq)
  have h₁ := mul_le_mul_of_nonneg_right (Int.cast_le (R:=ℝ) |>.mpr a) turnUnit_pos.le
  have h₂ := mul_le_mul_of_nonneg_right (Int.cast_le (R:=ℝ) |>.mpr b) turnUnit_pos.le
  push_cast at h₁ h₂
  apply abs_le.mpr
  constructor <;> linarith only [h₁,h₂,ha.1,ha.2,add_axis w,add_axis v,circle]

end
end ElevenPilot.Short
