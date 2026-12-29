module
public import ElevenEndpoints

@[expose] public section

/-! # Certified rectangle pruning by the radial and disk constraints -/

namespace ElevenPilot
open Twelve Twelve.Three Real
noncomputable section
set_option maxHeartbeats 1400000

def HasKind (k : Bool) (q : Square) : Prop := if k then Inner q else ¬ Inner q

def lowX (w : Cell) := max 0 w.a
def lowY (w : Cell) := max 0 (max w.b (-w.d))
def bigY (w : Cell) := max (-w.b) w.d
def maxD (w : Cell) := w.c*w.c + bigY w*bigY w
def minD (w : Cell) := lowX w*lowX w + lowY w*lowY w
def minWall (w : Cell) := (lowX w+50000)*(lowX w+50000) + (lowY w+50000)*(lowY w+50000)

def impossibleCell (k : Bool) (w : Cell) : Bool :=
  decide (w.c < w.a ∨ w.d < w.b ∨ w.c < lowY w) ||
    if k then decide (maxD w ≤ 625000000 ∨ 10000000000 ≤ minD w)
    else decide (maxD w < 10000000000 ∨ 49017960000 < minWall w)

lemma bounds_cell {q : Square} {w : Cell} (n : Normalized q) (f : Fits w q) :
    (lowX w:ℝ) ≤ 100000*q.a ∧
    (lowY w:ℝ) ≤ 100000*|q.b| ∧ 100000*|q.b| ≤ (bigY w:ℝ) := by
  simp only [lowX,lowY,bigY,Int.cast_max,Int.cast_neg,Int.cast_zero,
    max_le_iff]
  refine ⟨⟨mul_nonneg (by norm_num) n.large.le,f.1⟩,⟨by positivity,?_,?_⟩,?_⟩
  · linarith only [f.2.1,le_abs_self q.b]
  · linarith only [f.2.2.2,neg_le_abs q.b]
  rcases le_total 0 q.b with h|h
  · exact le_max_of_le_right (by rw [abs_of_nonneg h];exact f.2.2.2)
  · exact le_max_of_le_left (by rw [abs_of_nonpos h,mul_neg];exact neg_le_neg f.2.1)

lemma metric_cell {q : Square} {w : Cell} (n : Normalized q) (f : Fits w q) :
    (minD w:ℝ) ≤ 10000000000*d2 q ∧
    10000000000*d2 q ≤ (maxD w:ℝ) ∧
    (minWall w:ℝ) ≤ 49017960000 := by
  have ⟨hx,hy,hz⟩ := bounds_cell n f
  have hx0 : 0 ≤ (lowX w:ℝ) := Int.cast_nonneg (le_max_left _ _)
  have hy0 : 0 ≤ (lowY w:ℝ) := Int.cast_nonneg (le_max_left _ _)
  have hy2 : |q.b|^2 = q.b^2 := sq_abs _
  have hxl := pow_le_pow_left₀ hx0 hx 2
  have hyl := pow_le_pow_left₀ hy0 hy 2
  have hxu := pow_le_pow_left₀ (hx0.trans hx) f.2.2.1 2
  have hyu := pow_le_pow_left₀ (hy0.trans hy) hz 2
  have hwx := pow_le_pow_left₀ (show 0 ≤ (lowX w:ℝ)+50000 by linarith)
    (add_le_add_left hx 50000) 2
  have hwy := pow_le_pow_left₀ (show 0 ≤ (lowY w:ℝ)+50000 by linarith)
    (add_le_add_left hy 50000) 2
  simp only [minD,maxD,minWall,d2]
  push_cast
  exact ⟨by linarith only [hxl,hyl,hy2],by linarith only [hxu,hyu,hy2],
    by linarith only [hwx,hwy,n.wall]⟩

theorem possible {k : Bool} {q : Square} {w : Cell} (n : Normalized q)
    (t : HasKind k q) (f : Fits w q) (h : impossibleCell k w = true) : False := by
  have ⟨hx,hy,hz⟩ := bounds_cell n f
  have ⟨d,e,b⟩ := metric_cell n f
  simp only [impossibleCell,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with (h|h|h)|h
  · exact (Int.cast_lt (R:=ℝ) |>.mpr h).not_ge (f.1.trans f.2.2.1)
  · exact (Int.cast_lt (R:=ℝ) |>.mpr h).not_ge (f.2.1.trans f.2.2.2)
  · exact (Int.cast_lt (R:=ℝ) |>.mpr h).not_ge
      (hy.trans ((mul_le_mul_of_nonneg_left n.folded (by norm_num)).trans f.2.2.1))
  cases k
  · have hq : 1 ≤ d2 q := le_of_not_gt (show ¬Inner q from t)
    simp only [Bool.false_eq_true, ↓reduceIte,decide_eq_true_eq] at h
    rcases h with a|a
    · have z := Int.cast_lt (R:=ℝ) |>.mpr a
      push_cast at z; linarith only [e,z,hq]
    · have z := Int.cast_lt (R:=ℝ) |>.mpr a
      push_cast at z; linarith only [b,z]
  · have hq : d2 q < 1 := t
    simp only [↓reduceIte, decide_eq_true_eq] at h
    rcases h with a|a
    · have z := Int.cast_le (R:=ℝ) |>.mpr a
      push_cast at z;linarith only [e,z,n.central]
    · have z := Int.cast_le (R:=ℝ) |>.mpr a
      push_cast at z;linarith only [d,z,hq]

def left (w : Cell) (x : ℤ) : Cell := {w with c := x}
def right (w : Cell) (x : ℤ) : Cell := {w with a := x}
def bottom (w : Cell) (y : ℤ) : Cell := {w with d := y}
def top (w : Cell) (y : ℤ) : Cell := {w with b := y}

lemma cutX {q : Square} {w : Cell} (f : Fits w q) (x : ℤ) :
    Fits (left w x) q ∨ Fits (right w x) q := by
  rcases le_total (100000*q.a) (x:ℝ) with h|h
  · exact Or.inl ⟨f.1,f.2.1,h,f.2.2.2⟩
  · exact Or.inr ⟨h,f.2⟩

lemma cutY {q : Square} {w : Cell} (f : Fits w q) (y : ℤ) :
    Fits (bottom w y) q ∨ Fits (top w y) q := by
  rcases le_total (100000*q.b) (y:ℝ) with h|h
  · exact Or.inl ⟨f.1,f.2.1,f.2.2.1,h⟩
  · exact Or.inr ⟨f.1,h,f.2.2⟩

def strip (w v : Cell) : Cell := ⟨v.a,w.b,v.c,w.d⟩
def narrowCell (k : Bool) (w v : Cell) : Bool :=
  (decide (v.a ≤ w.a) || impossibleCell k (left w v.a)) &&
  (decide (w.c ≤ v.c) || impossibleCell k (right w v.c)) &&
  (decide (v.b ≤ w.b) || impossibleCell k (bottom (strip w v) v.b)) &&
  (decide (w.d ≤ v.d) || impossibleCell k (top (strip w v) v.d))

theorem narrow_sound {k : Bool} {q : Square} {w v : Cell} (n : Normalized q)
    (t : HasKind k q) (f : Fits w q) (h : narrowCell k w v = true) : Fits v q := by
  simp only [narrowCell,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨a,c⟩,b⟩,d⟩ := h
  have ha : (v.a:ℝ) ≤ 100000*q.a := by
    rcases a with h|h
    · exact (Int.cast_le.mpr h).trans f.1
    · exact ((cutX f v.a).resolve_left fun e => possible n t e h).1
  have hc : 100000*q.a ≤ (v.c:ℝ) := by
    rcases c with h|h
    · exact f.2.2.1.trans (Int.cast_le.mpr h)
    · exact ((cutX f v.c).resolve_right fun e => possible n t e h).2.2.1
  have aux : Fits (strip w v) q := ⟨ha,f.2.1,hc,f.2.2.2⟩
  refine ⟨ha,?_,hc,?_⟩
  · rcases b with h|h
    · exact (Int.cast_le.mpr h).trans f.2.1
    · exact ((cutY aux v.b).resolve_left fun e => possible n t e h).2.1
  · rcases d with h|h
    · exact f.2.2.2.trans (Int.cast_le.mpr h)
    · exact ((cutY aux v.d).resolve_right fun e => possible n t e h).2.2.2

end
end ElevenPilot
