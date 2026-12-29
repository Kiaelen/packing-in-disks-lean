module
public import ElevenRegions

@[expose] public section

/-!
# Certified angular support tables

For a fixed inner center box and an outer square following it, a row
bounds the gap from the inner frame to the right endpoint of the outer
arc. The subdivision covers the full outer domain. The row also stores
an upper bound on the inner center direction relative to its frame.
-/

namespace ElevenPilot
open Twelve Twelve.Three Real ElevenOuter
noncomputable section
set_option maxHeartbeats 1200000

def coord (n : ℕ) : ℤ := .ofNat (n &&& 524287) - (262144:ℤ)
def unpack (n : ℕ) : Cell :=
  ⟨coord n,coord (n >>> 19),coord (n >>> 38),coord (n >>> 57)⟩
def angle16 (n : ℕ) : ℤ := .ofNat (n &&& 65535) - (32768:ℤ)

def original (n : ℕ) := unpack n
def clipped (n : ℕ) := unpack (n >>> 76)
def lowerBeta (n : ℕ) := angle16 (n >>> 152)
def negUpper (n : ℕ) := angle16 (n >>> 168)
def extent (n : ℕ) := angle16 (n >>> 184)

def outerRoot : Cell := ⟨0,-200000,200000,200000⟩
def innerRoot : Cell := ⟨0,-100000,100000,100000⟩

theorem outer_root {q : Square} (hn : Normalized q) : Fits outerRoot q := by
  have hw := hn.wall
  have hp := hn.large
  have hxy := abs_le.mp hn.folded
  have hx : q.a ≤ 2 := by nlinarith [sq_nonneg (|q.b|+1/2)]
  norm_num [Fits,outerRoot]
  exact ⟨by linarith,by linarith [hxy.1],by linarith,by linarith [hxy.2]⟩

theorem inner_root {q : Square} (hn : Normalized q) (hi : Inner q) : Fits innerRoot q := by
  have hw : q.a^2 + q.b^2 < 1 := hi
  have hp := hn.large
  have hxy := abs_le.mp hn.folded
  have hx : q.a ≤ 1 := by nlinarith [sq_nonneg q.b]
  norm_num [Fits,innerRoot]
  exact ⟨by linarith,by linarith [hxy.1],by linarith,by linarith [hxy.2]⟩

inductive Cover where
  | omitCell
  | endCell (n : ℕ)
  | cutA (x : ℤ) (l r : Cover)
  | cutB (y : ℤ) (b t : Cover)
  | clip (n : ℕ) (rest : Cover)

def terminal (w v : Cell) (l e : ℤ) (n : ℕ) : Bool :=
  let a := angle16 n
  let b := angle16 (n >>> 16)
  betaTest (reflect v) a && rightTest v b && frameBound w v (l+a) (e-b)

def checkCover (w : Cell) (l e : ℤ) (v : Cell) : Cover → Bool
  | .omitCell => impossibleCell false v
  | .endCell n => terminal w v l e n
  | .cutA x s t => checkCover w l e (left v x) s && checkCover w l e (right v x) t
  | .cutB y s t => checkCover w l e (bottom v y) s && checkCover w l e (top v y) t
  | .clip n t => narrowCell false v (unpack n) && checkCover w l e (unpack n) t

theorem cover_sound {q o : Square} (hn : Normalized o) (ho : ¬Inner o)
    {w : Cell} (fw : Fits w q)
    {l : ℤ} (hl : degrees l ≤ beta q.a q.b)
    (sep : ∀ z, q.inside z → ¬o.inside z) (ord : direction q ≤ direction o)
    {v : Cell} (fv : Fits v o) {e : ℤ} {T : Cover}
    (test : checkCover w l e v T = true) :
    q.θ + degrees e ≤ endpoint o := by
  induction T generalizing v with
  | omitCell => exact (possible (k:=false) hn ho fv test).elim
  | endCell n =>
    simp only [checkCover,terminal,Bool.and_eq_true] at test
    obtain ⟨⟨a,b⟩,c⟩ := test
    have ht := beta_upper_sound hn fv a
    have he := right_sound hn ho fv b
    have f := frameBound_sound c fw fv sep (by
      rw [degrees_add]
      unfold direction at ord
      linarith only [ord,ht,hl])
    rw [degrees_sub] at f
    unfold endpoint
    linarith only [f,he]
  | cutA x s t ih ij =>
    rw [checkCover,Bool.and_eq_true] at test
    rcases cutX fv x with h|h
    · exact ih h test.1
    · exact ij h test.2
  | cutB y s t ih ij =>
    rw [checkCover,Bool.and_eq_true] at test
    rcases cutY fv y with h|h
    · exact ih h test.1
    · exact ij h test.2
  | clip n t ih =>
    rw [checkCover,Bool.and_eq_true] at test
    exact ih (narrow_sound (k:=false) hn ho fv test.1) test.2

def validRow (r : ℕ) : Prop :=
  ∀ {q : Square}, Normalized q → Inner q → Fits (original r) q →
    Fits (clipped r) q ∧ beta q.a q.b ≤ -degrees (negUpper r) ∧
    ∀ {o : Square}, Normalized o → ¬Inner o →
      (∀ z, q.inside z → ¬o.inside z) → direction q ≤ direction o →
      q.θ + degrees (extent r) ≤ endpoint o

def checkRow (r : ℕ) (t : Cover) : Bool :=
  narrowCell true (original r) (clipped r) &&
  betaTest (clipped r) (lowerBeta r) &&
  betaTest (reflect (clipped r)) (negUpper r) &&
  (decide (extent r ≤ lowerBeta r+592) ||
    checkCover (clipped r) (lowerBeta r) (extent r) outerRoot t)

theorem row_sound {r : ℕ} {t : Cover} (h : checkRow r t = true) : validRow r := by
  intro q hn hi f
  simp only [checkRow,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := h
  have hq := narrow_sound (k:=true) hn hi f a
  have hlo := beta_sound hn hq b
  refine ⟨hq,beta_upper_sound hn hq c,?_⟩
  intro o ho hu sep ord
  rcases d with d|d
  · have e := degrees_mono d
    rw [degrees_add] at e
    have z := one_sided ho.folded (le_of_not_gt hu) ho.wall
    have h592 : degrees 592 = 37*π/360 := by unfold degrees unit;push_cast;ring
    unfold direction at ord
    unfold endpoint
    linarith only [e,hlo,z,h592,ord]
  · exact cover_sound ho hu hq hlo sep ord (outer_root ho) d

def goodRange (R : ℕ → ℕ) (a b : ℕ) : Prop :=
  ∀ i, a ≤ i → i < b → validRow (R i)

theorem singleRow {R : ℕ → ℕ} {a : ℕ} (t : Cover) (h : checkRow (R a) t = true) :
    goodRange R a (a+1) := by
  intro i lo hi
  rw [show i = a by omega]
  exact row_sound h

theorem mergeRows {R : ℕ → ℕ} {a b c : ℕ} (h : goodRange R a b) (g : goodRange R b c) :
    goodRange R a c := by
  intro i lo hi
  rcases lt_or_ge i b with e|e
  · exact h i lo e
  · exact g i e hi

end
end ElevenPilot
