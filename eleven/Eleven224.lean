module
public import Eleven224Reduction
public import PulseAtlasChecked
@[expose] public section

/-!
# Exclusion of the (2,2,4) branch

The center-cell reduction selects one of two reflected charts. For
each chart the four outer squares on the last interval are shared by
two six-term paths. The jointly propagated bounds meet at the last
common square. The checked closed cover exhausts its possible centers.
-/
namespace ElevenPilot
open Twelve StarterPanel Badge Badge.Pulse

theorem no224 {q t u : Square} {O : Fin 8 → Square} {s : ℝ}
    (h : ThreeCore q t u O s 2 2 4) (hs : s ≤ R^2) : False :=
  no224_of_ready h hs PulseAtlas.checked

end ElevenPilot
