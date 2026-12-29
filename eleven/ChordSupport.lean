module
public import ChordSweep
public import ElevenSupport

@[expose] public section

/-! ## Combining support sweeps with residual pointwise outer covers -/
namespace ElevenPilot.Chord
open Twelve Twelve.Three Real ElevenOuter ElevenPilot.Path
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192

def fast (p c : ℕ) : Bool :=
  betaTest (unpack p) (minBeta p) &&
  (decide (shortcut p=0) || fastTest (unpack p) (centre p) (shortcut p)) &&
  (!needCentre p || test (unpack p) (minBeta p) (centre p) 0 false (c >>> 6)) &&
  (!needReach p || test (unpack p) (centre p) (reach p-592) (reach p) true
    (c >>> (6+26*((c >>> 1) &&& 31))))

def accept (T : Codes) (p c : ℕ) : Bool :=
  if c &&& 1=0 then checkArg T p (c >>> 1) else fast p c

theorem fast_sound {p c : ℕ} (h : fast p c=true) : ValidArg p := by
  intro q nq iq fw
  simp only [fast,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hb,shortcutOk⟩,hc⟩,he⟩ := h
  have bl := beta_sound nq fw hb
  refine ⟨bl,?_⟩
  intro o no oo sep ord
  have cc : q.θ+degrees (centre p) ≤ direction o := by
    rcases shortcutOk with hf|hf
    · rcases le_or_gt (centre p) (minBeta p) with hu|hu
      · have hl := degrees_mono hu
        unfold direction at ord ⊢
        linarith only [bl,hl,ord]
      · have check := hc.resolve_left (by simp [needCentre,hu,hf])
        by_contra! bad
        refine test_sound no iq oo sep fw ?_ (by linarith only [bad]) (by simp) check
        unfold direction at ord ⊢
        linarith only [bl,ord]
    · obtain ⟨_,_,_,_,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10⟩ := fastTest_bound nq iq fw hf
      exact corner_support nq no iq oo sep ord e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  have h₁ := one_sided no.folded (le_of_not_gt oo) no.wall
  have h₂ : degrees 592 = 37*π/360 := by unfold degrees unit;push_cast;ring
  refine ⟨cc,?_⟩
  rcases le_or_gt (reach p) (centre p+592) with e|e
  · have he := degrees_mono e
    rw [degrees_add] at he
    unfold endpoint
    unfold direction at cc
    linarith only [h₁,h₂,he,cc]
  · have check := he.resolve_left (by simp [needReach,e])
    by_contra! bad
    refine test_sound no iq oo sep fw (by linarith only [cc]) ?_
      (fun _ => by linarith only [bad]) check
    unfold endpoint at bad
    rw [degrees_sub,direction]
    linarith only [h₁,h₂,bad]

theorem accept_sound {T : Codes} {n p code : ℕ} (tiles : TileSpan T n 0 n)
    (root : rootTile T n=true) (h : accept T p code=true) : ValidArg p := by
  unfold accept at h
  split at h
  · exact arg_sound tiles root h
  · exact fast_sound h

theorem single {T K : Codes} {n a : ℕ} (tiles : TileSpan T n 0 n)
    (root : rootTile T n=true) (code : ℕ) (h : accept T (K a) code=true) :
    ArgSpan K a (a+1) := by
  intro i lo hi
  rw [show i=a by omega]
  exact accept_sound tiles root h

theorem group {T K : Codes} {n a b : ℕ} (tiles : TileSpan T n 0 n)
    (root : rootTile T n=true) (codes : Codes)
    (h : sweep (fun i => accept T (K i) (codes i)) a (b-a)=true) :
    ArgSpan K a b := by
  intro i lo hi
  have hc := sweep_sound (f:=fun j => accept T (K j) (codes j)) (i:=i) h lo (by omega)
  intro q nq iq fw
  exact accept_sound tiles root hc nq iq fw

end
end ElevenPilot.Chord
