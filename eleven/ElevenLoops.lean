module
public import ElevenBands
@[expose] public section

/-! ## A full circuit from each of the three interior squares -/
namespace ElevenPilot.ThreeCore
open Twelve Real StarterPanel
noncomputable section
variable {q t u : Square} {O : Fin 8 → Square} {s : ℝ} {a b c : ℕ}

def loopBand (H : ThreeCore q t u O s a b c) (hs : s ≤ R^2)
    {x : Square} {l : ℕ} (hx : Cut O x l) (hl : l ≤ 8) (hd : direction q ≤ direction x) :
    Band x (jump x 1) 8 :=
  H.between hs hx (H.next_cut hd hx) _ (by omega) le_rfl (by omega)
    (by rw [jump_direction,Int.cast_one,one_mul])

def qqBand (H : ThreeCore q t u O s a b c) (hs : s ≤ R^2) : Band q (jump q 1) 8 :=
  H.loopBand hs H.qCut (by decide) le_rfl

def ttBand (H : ThreeCore q t u O s a b c) (hs : s ≤ R^2) : Band t (jump t 1) 8 :=
  H.loopBand hs H.tCut (by have := H.sum; omega) H.cycle.1.ordered

def uuBand (H : ThreeCore q t u O s a b c) (hs : s ≤ R^2) : Band u (jump u 1) 8 :=
  H.loopBand hs H.uCut (by have := H.sum; omega) (H.cycle.1.ordered.trans H.cycle.2.1.ordered)

end
end ElevenPilot.ThreeCore
