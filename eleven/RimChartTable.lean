module
public import RimNear
public import ElevenLink
@[expose] public section

/-! ## The analytic chart and its integer reference coefficients

All columns except k are in millionths. The angle a is relative to
the axis of the last outer square. The other coefficients give local
coordinates, the unturned axis after rotation, and world coordinates.
The angle grid index k is used only for checking sine and cosine.
-/
namespace ElevenPilot.Clearing
open Real Twelve Pressure
noncomputable section

structure Sample where
  x : ℤ
  y : ℤ
  a : ℤ
  c : ℤ
  s : ℤ
  X : ℤ
  Y : ℤ
  k : ℕ

def model : Fin 8 → Sample :=
  ![⟨476229,-540184,-3141593,1000000,0,476229,-540184,0⟩,
    ⟨1476229,-497859,-3141593,1000000,0,1476229,-497859,0⟩,
    ⟨1474062,502141,-3141593,1000000,0,1474062,502141,0⟩,
    ⟨1656666,0,-1976103,394301,918981,653225,1522445,68380⟩,
    ⟨1128253,-1000000,-489427,-882602,470120,-525678,1413017,155605⟩,
    ⟨1656666,0,-489427,-882602,470120,-1462177,778832,155605⟩,
    ⟨1523771,397530,0,-1000000,0,-1523771,-397530,184320⟩,
    ⟨656666,32953,-1976103,394301,918981,228640,616457,68380⟩]

def val (x : ℤ) : ℝ := x/1000000

def leading (g : Square) := 94/100*(g.b-397530/1000000)

def Simple (F : Fin 8 → Square) : Prop := ∀ i,
  |(F i).a-val (model i).x| ≤ 5/1000 ∧
  |(F i).b-val (model i).y| ≤ 5/1000 ∧
  |(F i).θ-(F 6).θ-val (model i).a| ≤ 5/1000

end
end ElevenPilot.Clearing
