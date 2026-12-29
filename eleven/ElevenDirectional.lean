module
public import ElevenPairs

@[expose] public section

/-!
# Directional support of a radial cell

The same subdivision language as for endpoint tables, but the
terminal test uses the outer center angle instead of its endpoint.
-/
namespace ElevenPilot.Directional
open Twelve Twelve.Three Real ElevenOuter
noncomputable section
set_option maxHeartbeats 1200000

def terminal (w v : Cell) (l e : ℤ) (n : ℕ) : Bool :=
  let a := angle16 n
  let b := angle16 (n >>> 16)
  betaTest (reflect v) a && betaTest v b && frameBound w v (l+a) (e-b)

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
    q.θ + degrees e ≤ direction o := by
  induction T generalizing v with
  | omitCell => exact (possible (k:=false) hn ho fv test).elim
  | endCell n =>
    simp only [checkCover,terminal,Bool.and_eq_true] at test
    obtain ⟨⟨a,b⟩,c⟩ := test
    have ht := beta_upper_sound hn fv a
    have he := beta_sound hn fv b
    have f := frameBound_sound c fw fv sep (by
      rw [degrees_add]
      unfold direction at ord
      linarith only [ord,ht,hl])
    rw [degrees_sub] at f
    unfold direction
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
      q.θ + degrees (extent r) ≤ direction o

def checkRow (r : ℕ) (t : Cover) : Bool :=
  narrowCell true (original r) (clipped r) &&
  betaTest (clipped r) (lowerBeta r) &&
  betaTest (reflect (clipped r)) (negUpper r) &&
  (decide (extent r ≤ lowerBeta r) ||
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
    unfold direction at ord ⊢
    linarith only [e,hlo,ord]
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
end ElevenPilot.Directional
