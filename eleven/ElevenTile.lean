module
public import ElevenCover

@[expose] public section

/-!
# Shared subdivision of the outer disk

An outer tile is checked once. References to descendants are legal only
when they jointly cover the parent and point inside the verified table.
An empty tile has no semantic obligations.
-/
namespace ElevenPilot.Path
open Twelve Twelve.Three ElevenOuter Real
noncomputable section

set_option maxHeartbeats 1400000
set_option maxRecDepth 16384

abbrev Codes := ℕ → ℕ

def sweep (f : ℕ → Bool) (a : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => f (a+n) && sweep f a n

theorem sweep_sound {f : ℕ → Bool} {a n i : ℕ}
    (h : sweep f a n=true) (ha : a ≤ i) (hb : i < a+n) : f i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sweep,Bool.and_eq_true] at h
    rcases lt_or_ge i (a+n) with e|e
    · exact ih h.2 e
    · exact (show i=a+n by omega).symm ▸ h.1

def dead (t : ℕ) := t.testBit 200
def opens (t : ℕ) := t.testBit 201
def horizontal (t : ℕ) := t.testBit 202
def childL (t : ℕ) := (t >>> 203) &&& 1048575
def childR (t : ℕ) := (t >>> 223) &&& 1048575

def splitTiles (T : Codes) (n t : ℕ) : Bool :=
  let w := clipped t
  let a := original (T (childL t))
  let b := original (T (childR t))
  decide (childL t < n ∧ childR t < n) &&
  if horizontal t then
    decide (a.a≤w.a ∧ b.a≤a.c ∧ w.c≤b.c ∧ a.b≤w.b ∧ b.b≤w.b ∧ w.d≤a.d ∧ w.d≤b.d)
  else
    decide (a.b≤w.b ∧ b.b≤a.d ∧ w.d≤b.d ∧ a.a≤w.a ∧ b.a≤w.a ∧ w.c≤a.c ∧ w.c≤b.c)

theorem splitTiles_sound {T : Codes} {n t : ℕ} {o : Square}
    (h : splitTiles T n t=true) (f : Fits (clipped t) o) :
    (childL t<n ∧ Fits (original (T (childL t))) o) ∨
    (childR t<n ∧ Fits (original (T (childR t))) o) := by
  simp only [splitTiles,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hl,hr⟩,h⟩ := h
  split at h <;> rw [decide_eq_true_eq] at h
  · obtain ⟨a,b,c,d,e,g,k⟩ := h
    rcases le_total (100000*o.a) ((original (T (childL t))).c:ℝ) with x|x
    · exact .inl ⟨hl,(Int.cast_le.mpr a).trans f.1,(Int.cast_le.mpr d).trans f.2.1,x,
        f.2.2.2.trans (Int.cast_le.mpr g)⟩
    · exact .inr ⟨hr,(Int.cast_le.mpr b).trans x,(Int.cast_le.mpr e).trans f.2.1,
        f.2.2.1.trans (Int.cast_le.mpr c),f.2.2.2.trans (Int.cast_le.mpr k)⟩
  · obtain ⟨a,b,c,d,e,g,k⟩ := h
    rcases le_total (100000*o.b) ((original (T (childL t))).d:ℝ) with x|x
    · exact .inl ⟨hl,(Int.cast_le.mpr d).trans f.1,(Int.cast_le.mpr a).trans f.2.1,
        f.2.2.1.trans (Int.cast_le.mpr g),x⟩
    · exact .inr ⟨hr,(Int.cast_le.mpr e).trans f.1,(Int.cast_le.mpr b).trans x,
        f.2.2.1.trans (Int.cast_le.mpr k),f.2.2.2.trans (Int.cast_le.mpr c)⟩

def checkTile (T : Codes) (n i : ℕ) : Bool :=
  let t := T i
  if dead t then
    impossibleCell false (original t) ||
    (narrowCell false (original t) (clipped t) && impossibleCell false (clipped t))
  else
    narrowCell false (original t) (clipped t) &&
    betaTest (clipped t) (lowerBeta t) &&
    betaTest (reflect (clipped t)) (negUpper t) &&
    rightTest (clipped t) (extent t) &&
    (!opens t || splitTiles T n t)

def ValidTile (T : Codes) (n t : ℕ) : Prop :=
  ∀ {o : Square}, Normalized o → ¬Inner o → Fits (original t) o →
    dead t=false ∧ Fits (clipped t) o ∧ degrees (lowerBeta t) ≤ beta o.a o.b ∧
    beta o.a o.b ≤ -degrees (negUpper t) ∧ degrees (extent t) ≤ hi o.a o.b ∧
    (opens t=true →
      (childL t<n ∧ Fits (original (T (childL t))) o) ∨
      (childR t<n ∧ Fits (original (T (childR t))) o))

theorem checkTile_sound {T : Codes} {n i : ℕ}
    (h : checkTile T n i=true) : ValidTile T n (T i) := by
  intro o hn ho f
  simp only [checkTile] at h
  split at h
  · simp only [Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with h|h
    · exact (possible (k:=false) hn ho f h).elim
    · exact (possible (k:=false) hn ho (narrow_sound (k:=false) hn ho f h.1) h.2).elim
  · next hd =>
    simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := h
    have fc := narrow_sound (k:=false) hn ho f h1
    refine ⟨Bool.eq_false_iff.mpr hd,fc,beta_sound hn fc h2,beta_upper_sound hn fc h3,
      right_sound hn ho fc h4,?_⟩
    intro he
    exact splitTiles_sound (h5.resolve_left (by simp [he])) fc

def TileSpan (T : Codes) (n a b : ℕ) : Prop :=
  ∀ i, a ≤ i → i < b → ValidTile T n (T i)

theorem verifyTiles {T : Codes} {n a b : ℕ}
    (h : sweep (checkTile T n) a (b-a)=true) : TileSpan T n a b := by
  intro i ha hb
  exact checkTile_sound (sweep_sound h ha (by omega))

theorem mergeTiles {T : Codes} {n a b c : ℕ}
    (f : TileSpan T n a b) (g : TileSpan T n b c) : TileSpan T n a c := by
  intro i ha hc
  rcases lt_or_ge i b with hb|hb
  · exact f _ ha hb
  · exact g _ hb hc

def rootTile (T : Codes) (n : ℕ) : Bool :=
  decide (0<n) && narrowCell false outerRoot (original (T 0))

end
end ElevenPilot.Path
