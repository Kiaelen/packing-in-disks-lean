module
public import PulseLaw
@[expose] public section

/-! ## Composing the individually replayable ranges of a table -/
namespace ElevenPilot.Badge.Pulse.Rail
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

def nodeOK (D : Rail) (d i : ℕ) : Prop :=
  testRange (fun k => decide (2*D.size-1 ≤ k) || D.checkNode (k+1)) d i = true

def stageOK (D : Rail) (n : ℕ) (code : ℕ → ℤ) (h : ℕ → Cue) (d i : ℕ) : Prop :=
  testRange (fun k => decide (D.size ≤ k) || stage n code (D.leaf k) (h k)) d i = true

variable {D : Rail} {d i n : ℕ} {code : ℕ → ℤ} {h : ℕ → Cue}

theorem nodeOK.split (a : D.nodeOK d i) (b : D.nodeOK d (i+2^d)) : D.nodeOK (d+1) i := by
  rw [nodeOK,testRange,Bool.and_eq_true]
  exact ⟨a,b⟩

theorem stageOK.split (a : D.stageOK n code h d i) (b : D.stageOK n code h d (i+2^d)) :
    D.stageOK n code h (d+1) i := by
  rw [stageOK,testRange,Bool.and_eq_true]
  exact ⟨a,b⟩

theorem compose (hc : D.panel.coherent = true) (hn : 5+2*n ≤ D.count)
    (hv : D.nodeOK ((2*D.size-1).log2+1) 0)
    (hw : D.stageOK n code h (D.size.log2+1) 0)
    (hs : D.Clear D.depth 1 1) : D.Ready n code h := by
  refine ⟨?_,hs,?_⟩
  · rw [verify,Bool.and_eq_true]
    exact ⟨hc,hv⟩
  · rw [rows,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨hn,hw⟩

end ElevenPilot.Badge.Pulse.Rail
