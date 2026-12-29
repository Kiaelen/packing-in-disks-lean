module
public import ElevenTile
public import ElevenPositive
public import CornerSupport
public import GapLength

@[expose] public section

/-!
# Direction and endpoint lower bounds with a shared outer tree

A support record contains an inner rectangle, a local direction lower
bound, and two outgoing lower bounds. A positive-definite quadratic
can discharge the direction test before subdivision. Every remaining
test uses an exact finite cover of the outer domain.
-/
namespace ElevenPilot.Path
open Twelve Twelve.Three ElevenOuter Real
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

def minBeta (p : ℕ) := angle16 (p >>> 76)
def centre (p : ℕ) := angle16 (p >>> 92)
def reach (p : ℕ) := angle16 (p >>> 108)
def shortcut (p : ℕ) := p >>> 124

def needCentre (p : ℕ) : Bool := decide (minBeta p < centre p ∧ shortcut p=0)
def needReach (p : ℕ) : Bool := decide (centre p+592 < reach p)

def supportBound (p t : ℕ) : ℤ :=
  let a := if needCentre p then centre p-lowerBeta t else -32768
  let b := if needReach p then reach p-extent t else -32768
  max a b

def tip (p t : ℕ) : Bool :=
  frameBound (unpack p) (clipped t) (minBeta p+negUpper t) (supportBound p t)

/-- An internal node starts with a one bit and a sixteen-bit offset.
Both subproofs must succeed, even for offsets chosen maliciously. -/
def walk (T : Codes) (p : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n+1, i, code =>
    let t := T i
    dead t || if code &&& 1 = 0 then tip p t
    else opens t &&
      walk T p n (childL t) (code >>> 17) &&
      walk T p n (childR t) (code >>> (17+((code >>> 1) &&& 65535)))

def Needed (p : ℕ) (q o : Square) : Prop :=
  (needCentre p=true → q.θ+degrees (centre p) ≤ direction o) ∧
  (needReach p=true → q.θ+degrees (reach p) ≤ endpoint o)

theorem walk_sound {T : Codes} {n p : ℕ} (tiles : TileSpan T n 0 n)
    {q o : Square} (fw : Fits (unpack p) q)
    (bl : degrees (minBeta p) ≤ beta q.a q.b)
    (no : Normalized o) (oo : ¬Inner o)
    (sep : ∀ z, q.inside z → ¬o.inside z) (ord : direction q ≤ direction o)
    {d i code : ℕ} (fi : Fits (original (T i)) o) (hi : i<n)
    (h : walk T p d i code=true) : Needed p q o := by
  induction d generalizing i code with
  | zero => simp [walk] at h
  | succ d ih =>
    obtain ⟨hd,ft,b₁,b₂,b₃,k⟩ := tiles i (Nat.zero_le _) hi no oo fi
    simp only [walk,hd,Bool.false_or] at h
    split at h
    · have f := frameBound_sound h fw ft sep (by
        rw [degrees_add]
        unfold direction at ord
        linarith only [bl,ord,b₂])
      constructor
      · intro he
        have hm : centre p-lowerBeta (T i) ≤ supportBound p (T i) := by
          unfold supportBound
          rw [ite_eq_left he]
          exact le_max_left _ _
        have e := (degrees_mono hm).trans f
        rw [degrees_sub] at e
        unfold direction
        linarith only [e,b₁]
      · intro he
        have hm : reach p-extent (T i) ≤ supportBound p (T i) := by
          unfold supportBound
          rw [ite_eq_left he]
          exact le_max_right _ _
        have e := (degrees_mono hm).trans f
        rw [degrees_sub] at e
        unfold endpoint
        linarith only [e,b₃]
    · simp only [Bool.and_eq_true] at h
      rcases k h.1.1 with ⟨a,b⟩|⟨a,b⟩
      · exact ih b a h.1.2
      · exact ih b a h.2

def checkArg (T : Codes) (p code : ℕ) : Bool :=
  betaTest (unpack p) (minBeta p) &&
  (decide (shortcut p=0) || fastTest (unpack p) (centre p) (shortcut p)) &&
  ((!needCentre p && !needReach p) || walk T p 32 0 code)

def ValidArg (p : ℕ) : Prop :=
  ∀ {q : Square}, Normalized q → Inner q → Fits (unpack p) q →
    degrees (minBeta p) ≤ beta q.a q.b ∧ Forward q (degrees (centre p)) (degrees (reach p))

theorem arg_sound {T : Codes} {n p code : ℕ} (tiles : TileSpan T n 0 n)
    (root : rootTile T n=true) (h : checkArg T p code=true) : ValidArg p := by
  intro q nq iq fw
  simp only [checkArg,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hb,fast⟩,hc⟩ := h
  have bl := beta_sound nq fw hb
  refine ⟨bl,?_⟩
  intro o no oo sep ord
  have H : Needed p q o := by
    rcases hc with ⟨a,b⟩|h
    · exact ⟨fun he => by simp [he] at a,fun he => by simp [he] at b⟩
    · simp only [rootTile,Bool.and_eq_true,decide_eq_true_eq] at root
      exact walk_sound tiles fw bl no oo sep ord
        (narrow_sound (k:=false) no oo (outer_root no) root.2) root.1 h
  have cc : q.θ+degrees (centre p) ≤ direction o := by
    rcases fast with hf|hf
    · rcases le_or_gt (centre p) (minBeta p) with he|he
      · have hl := degrees_mono he
        unfold direction at ord ⊢
        linarith only [bl,hl,ord]
      · exact H.1 (by simp [needCentre,he,hf])
    · obtain ⟨X,Y,A,B,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10⟩ := fastTest_bound nq iq fw hf
      exact corner_support nq no iq oo sep ord e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  refine ⟨cc,?_⟩
  rcases le_or_gt (reach p) (centre p+592) with e|e
  · have h₁ := one_sided no.folded (le_of_not_gt oo) no.wall
    have h₂ := degrees_mono e
    rw [degrees_add] at h₂
    have h₃ : degrees 592 = 37*π/360 := by unfold degrees unit;push_cast;ring
    unfold endpoint
    unfold direction at cc
    linarith only [h₁,h₂,h₃,cc]
  · exact H.2 (by simp [needReach,e])

def ArgSpan (K : Codes) (a b : ℕ) : Prop :=
  ∀ i, a ≤ i → i < b → ValidArg (K i)

theorem oneArg {T K : Codes} {n a : ℕ} (tiles : TileSpan T n 0 n)
    (root : rootTile T n=true) (code : ℕ) (h : checkArg T (K a) code=true) :
    ArgSpan K a (a+1) := by
  intro i lo hi
  rw [show i=a by omega]
  exact arg_sound tiles root h

theorem someArgs {T K : Codes} {n a b : ℕ} (tiles : TileSpan T n 0 n)
    (root : rootTile T n=true) (codes : Codes)
    (h : sweep (fun i => checkArg T (K i) (codes i)) a (b-a)=true) :
    ArgSpan K a b := by
  intro i lo hi
  have hc := sweep_sound (f:=fun j => checkArg T (K j) (codes j)) (i:=i) h lo (by omega)
  intro q nq iq fw
  exact arg_sound (p:=K i) (code:=codes i) tiles root hc nq iq fw

theorem mergeArgs {K : Codes} {a b c : ℕ}
    (h : ArgSpan K a b) (g : ArgSpan K b c) : ArgSpan K a c := by
  intro i lo hi
  rcases lt_or_ge i b with e|e
  · exact h i lo e
  · exact g i e hi

end
end ElevenPilot.Path
