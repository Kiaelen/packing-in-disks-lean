module
public import TurnFourData
public import TurnFront
@[expose] public section

namespace ElevenPilot.Front224
open Mesh Twelve StarterPanel

theorem frontier {q t u : Square} {O : Fin 8 → Square} {s : ℝ}
    (h : ThreeCore q t u O s 2 2 4) (hs : s ≤ R^2) :
    Four.Listed Front233.sheet prices q t u :=
  Four.frontier h hs Front233.valid valid Front233.cover_ok

end ElevenPilot.Front224
