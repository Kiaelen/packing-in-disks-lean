module
public import PulsePrice
@[expose] public section

/-! ## Binding both terminal prices to one square -/
namespace ElevenPilot.Badge.Pulse
open Real Twelve Twelve.Three Pressure
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

def reverse (w : Cell) : Cell := ⟨-w.c,-w.d,-w.a,-w.b⟩
def reflect (w : Cell) : Cell := ⟨w.a,-w.d,w.c,-w.b⟩

structure Court where
  rail : Rail
  shade : Shadow
  n : ℕ
  code : ℕ → ℤ

namespace Court

def Valid (C : Court) : Prop :=
  (∃ h, C.rail.Ready C.n C.code h) ∧ C.shade.verify C.rail C.n = true

def bill (C : Court) (f r : ℕ) : Bill := ⟨C.n,C.code,f,r⟩

def audit (C : Court) (w : Cell) (f r : ℕ) (page : ℕ → ℕ) : Bool :=
  C.shade.trace C.rail C.n (reverse w) f page C.rail.depth 1 0 &&
  C.shade.trace C.rail C.n (reverse (reflect w)) r page C.rail.depth 1 1

variable {C : Court} {q t u : Square} {b c : Bool} {w : Cell}
  {f r : ℕ} {page : ℕ → ℕ}

theorem audit_sound (hv : C.Valid) (h : Ridge q t u b c)
    (hw : Fits w (pivot h)) (ha : C.audit w f r page = true) :
    (C.bill f r).Valid h := by
  rw [audit,Bool.and_eq_true] at ha
  obtain ⟨⟨g,v⟩,hs⟩ := hv
  have hi : 0 < C.rail.count := by have := v.count;omega
  have ho : Normalized (pivot h) := h.leftPath.reflect.norm 0
  have oo : ¬Inner (pivot h) := h.leftPath.reflect.outer 0
  have wf : Fits (reverse w) (Shadow.back (pivot h)) := by
    simp only [Fits,reverse,Shadow.back,Int.cast_neg,mul_neg,neg_le_neg_iff]
    exact ⟨hw.2.2.1,hw.2.2.2,hw.1,hw.2.1⟩
  have wr : Fits (reverse (reflect w)) (Shadow.back (mirror (pivot h))) := by
    simp only [Fits,reverse,reflect,Shadow.back,mirror,Int.cast_neg,mul_neg,
      neg_neg,neg_le_neg_iff]
    exact ⟨hw.2.2.1,hw.2.1,hw.1,hw.2.2.2⟩
  have oom : ¬Inner (mirror (pivot h)) := by simpa [Inner,d2,mirror] using oo
  have tk (x : ℤ) : tick (-x) = -tick x := by simp only [tick,Int.cast_neg,neg_mul]
  constructor
  · apply standard h v.standard
    have he : FaceBound (pivot h) (C.rail.weight (lane 0)) (-tick (Packed.read f 0)) :=
      Shadow.exposed v.verify hs hi ho oo wf (by omega : 0 < C.n+2) ha.1
    change FaceBound (pivot h) (C.rail.weight (lane 0)) (tick (-Packed.read f 0))
    rw [tk];exact he
  · apply special h v.special
    have he : FaceBound (pivot h) (C.rail.weight (lane 1)) (-tick (Packed.read f 1)) :=
      Shadow.exposed v.verify hs hi ho oo wf (by omega : 1 < C.n+2) ha.1
    change FaceBound (pivot h) (C.rail.weight (lane 1)) (tick (-Packed.read f 1))
    rw [tk];exact he
  · intro i hi'
    change i < C.n at hi'
    apply incoming h (v.main i hi')
    have he : FaceBound (mirror (pivot h)) (C.rail.weight (lane (i+2))) (-tick (Packed.read r (i+2))) :=
      Shadow.exposed v.verify hs hi (norm_mirror ho) oom wr (by omega : i+2 < C.n+2) ha.2
    have eq : lane (i+2) = 6+2*i := by
      rw [lane,ite_eq_right (by omega),ite_eq_right (by omega)]
      ring
    rw [eq] at he
    change FaceBound (mirror (pivot h)) (C.rail.weight (6+2*i)) (tick (-Packed.read r (i+2)))
    rw [tk];exact he

end Court
end ElevenPilot.Badge.Pulse
