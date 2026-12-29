module
public import ShortTight
@[expose] public section

/-! ## Exact clipping rules for the exceptional case -/
namespace ElevenPilot.Short
open Real Twelve Twelve.Three Mesh
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def tidy (w : Cell) : Cell :=
  if 0 ≤ w.b then cut w else
  if w.d ≤ 0 then reflect (cut (reflect w)) else w

def plusClip (w : Cell) : Cell :=
  let a := min w.c (75000-w.b)
  let b := min w.d (75000-w.a)
  if 30000 ≤ w.a ∧ 30000 ≤ w.b then
    ⟨w.a,w.b,min a ((587000-10*w.b+6)/7),min b ((587000-7*w.a+9)/10)⟩
  else ⟨w.a,w.b,a,b⟩

def minusClip (w : Cell) : Cell :=
  let a := min w.c (75000+w.d)
  let b := max w.b (w.a-75000)
  if 30000 ≤ w.a ∧ w.d ≤ -30000 then
    ⟨w.a,max b (-((587000-10*w.a+6)/7)),min a ((587000+7*w.d+9)/10),w.d⟩
  else ⟨w.a,b,a,w.d⟩

def clip (w : Cell) : Cell :=
  if 0 ≤ w.b then plusClip w else if w.d ≤ 0 then minusClip w else w

def shape (w : Chart) : Chart :=
  {w with q := tidy (clip w.q),t := tidy w.t,u := tidy w.u}

def sane (w : Cell) : Bool := decide (w.a ≤ w.c ∧ w.b ≤ w.d)

def alive (w : Chart) : Bool := w.possible && sane w.q && sane w.t && sane w.u

def halfBox (w : Cell) (y upper : Bool) (k : ℤ) : Cell :=
  if y then (if upper then {w with b:=k} else {w with d:=k})
  else if upper then {w with a:=k} else {w with c:=k}

inductive Place | q | t | u

def halfChart (w : Chart) (i : Place) (y upper : Bool) (k : ℤ) : Chart :=
  match i with
  | .q => {w with q := halfBox w.q y upper k}
  | .t => {w with t := halfBox w.t y upper k}
  | .u => {w with u := halfBox w.u y upper k}

noncomputable section
variable {q t u : Square} {w : Cell} {z : Chart}

theorem tidy_fit (h : InnerBounds q) (hw : Fits w q) : Fits (tidy w) q := by
  unfold tidy
  split
  · exact cut_fit h hw
  split
  · exact fits_reflect (cut_fit (bounds_mirror h) (fits_mirror hw))
  · exact hw

private theorem div7 (z : ℤ) : (z:ℝ) ≤ 7 * (↑((z+6)/7:ℤ):ℝ) := by
  exact_mod_cast (show z ≤ 7*((z+6)/7) by omega)

private theorem div10 (z : ℤ) : (z:ℝ) ≤ 10 * (↑((z+9)/10:ℤ):ℝ) := by
  exact_mod_cast (show z ≤ 10*((z+9)/10) by omega)

theorem plus_fit (h : Poor q) (hw : Fits w q) : Fits (plusClip w) q := by
  obtain ⟨a,b,c,d⟩ := hw
  have hc : 100000*q.a ≤ (↑(min w.c (75000-w.b):ℤ):ℝ) := by
    push_cast
    exact le_min c (by linarith only [h.roof,le_abs_self q.b,b])
  have hd : 100000*q.b ≤ (↑(min w.d (75000-w.a):ℤ):ℝ) := by
    push_cast
    exact le_min d (by linarith only [h.roof,le_abs_self q.b,a])
  unfold plusClip
  dsimp only
  split
  · next he =>
    have h₁ := Int.cast_le (R:=ℝ) |>.mpr he.2
    push_cast at h₁
    have hh := h.pos (by linarith only [b,h₁])
    refine ⟨a,b,?_,?_⟩
    · dsimp only
      rw [Int.cast_min]
      have e := div7 (587000-10*w.b)
      push_cast at e
      exact le_min hc (by linarith only [hh,b,e])
    · dsimp only
      rw [Int.cast_min]
      have e := div10 (587000-7*w.a)
      push_cast at e
      exact le_min hd (by linarith only [hh,a,e])
  · exact ⟨a,b,hc,hd⟩

theorem minus_fit (h : Poor q) (hw : Fits w q) : Fits (minusClip w) q := by
  obtain ⟨a,b,c,d⟩ := hw
  have hc : 100000*q.a ≤ (↑(min w.c (75000+w.d):ℤ):ℝ) := by
    push_cast
    exact le_min c (by linarith only [h.roof,neg_le_abs q.b,d])
  have hb : (↑(max w.b (w.a-75000):ℤ):ℝ) ≤ 100000*q.b := by
    push_cast
    exact max_le b (by linarith only [h.roof,neg_le_abs q.b,a])
  unfold minusClip
  dsimp only
  split
  · next he =>
    have h₁ := Int.cast_le (R:=ℝ) |>.mpr he.2
    push_cast at h₁
    have hh := h.neg (by linarith only [d,h₁])
    refine ⟨a,?_,?_,d⟩
    · dsimp only
      rw [Int.cast_max,Int.cast_neg]
      have e := div7 (587000-10*w.a)
      push_cast at e
      exact max_le hb (by linarith only [hh,a,e])
    · dsimp only
      rw [Int.cast_min]
      have e := div10 (587000+7*w.d)
      push_cast at e
      exact le_min hc (by linarith only [hh,d,e])
  · exact ⟨a,hb,hc,d⟩

theorem clip_fit (h : Poor q) (hw : Fits w q) : Fits (clip w) q := by
  unfold clip
  split
  · exact plus_fit h hw
  split
  · exact minus_fit h hw
  · exact hw

theorem shape_fit {f b : ℝ} (a : Frame q t u f b) (h : Poor q)
    (hz : z.Contains q t u) : (shape z).Contains q t u :=
  ⟨tidy_fit a.hq (clip_fit h hz.1),tidy_fit a.ht hz.2.1,tidy_fit a.hu hz.2.2.1,hz.2.2.2⟩

theorem sane_of (h : Fits w q) : sane w = true := by
  rw [sane,decide_eq_true_eq]
  exact ⟨Int.cast_le (R:=ℝ) |>.mp (h.1.trans h.2.2.1),
         Int.cast_le (R:=ℝ) |>.mp (h.2.1.trans h.2.2.2)⟩

theorem alive_of (h : z.Contains q t u) : alive z = true := by
  simp only [alive,Chart.live h,sane_of h.1,sane_of h.2.1,sane_of h.2.2.1,Bool.true_and]

theorem halves (h : Fits w q) (y : Bool) (k : ℤ) :
    Fits (halfBox w y false k) q ∨ Fits (halfBox w y true k) q := by
  cases y
  · rcases le_total (100000*q.a) (k:ℝ) with e|e
    · exact .inl ⟨h.1,h.2.1,e,h.2.2.2⟩
    · exact .inr ⟨e,h.2⟩
  · rcases le_total (100000*q.b) (k:ℝ) with e|e
    · exact .inl ⟨h.1,h.2.1,h.2.2.1,e⟩
    · exact .inr ⟨h.1,e,h.2.2⟩

theorem halves_chart (h : z.Contains q t u) (i : Place) (y : Bool) (k : ℤ) :
    (halfChart z i y false k).Contains q t u ∨ (halfChart z i y true k).Contains q t u := by
  cases i
  · exact (halves h.1 y k).imp (fun e => ⟨e,h.2⟩) (fun e => ⟨e,h.2⟩)
  · exact (halves h.2.1 y k).imp (fun e => ⟨h.1,e,h.2.2⟩) (fun e => ⟨h.1,e,h.2.2⟩)
  · exact (halves h.2.2.1 y k).imp (fun e => ⟨h.1,h.2.1,e,h.2.2.2⟩)
      (fun e => ⟨h.1,h.2.1,e,h.2.2.2⟩)

end
end ElevenPilot.Short
