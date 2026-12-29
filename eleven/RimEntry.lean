module
public import RimWhole
public import RimBoostRate
public import SeamFifth
public import ElevenOuterGap
@[expose] public section

/-! ## Common coordinates supplied to the eight-site linear inequalities -/
namespace ElevenPilot.Clearing
open Real Twelve Pressure Pressure.Rim Pressure.Rim.Track StarterPanel
noncomputable section
set_option maxHeartbeats 2200000

def origin (F : Fin 8 → Square) := (F 0).θ+rate*((F 0).a+1/2)

def sites (t o₂ o₃ o₄ o₅ o₆ o₇ u : Square) : Fin 8 → Square :=
  ![t,o₂,positive o₃,o₄,Seam.fifth o₅,o₆,o₇,u]

def front (t u : Square) (O : Fin 8 → Square) (c : Bool) : Fin 8 → Square :=
  sites (mirror (Pressure.face (mirror t) c)) (O 2) (O 3) (O 4) (O 5) (O 6) (O 7) u

def back (q u : Square) (O : Fin 8 → Square) (b : Bool) : Fin 8 → Square :=
  sites (mirror (jump (Pressure.face q b) 1)) (mirror (O 7)) (mirror (O 6)) (mirror (O 5))
    (mirror (O 4)) (mirror (O 3)) (mirror (O 2)) (mirror u)

structure Link (q t : Square) (d : ℤ) : Prop where
  sep : ∀ p, q.inside p → ¬t.inside p
  ordered : direction q + tick d ≤ direction t

structure FifthBand (p : Square) (z : ℝ) : Prop where
  x : 64/100 ≤ p.a
  X : p.a ≤ 134/100
  y : -140/100 ≤ p.b
  Y : p.b ≤ -72/100
  total : 202/100 ≤ p.a-p.b
  radius : (145/100:ℝ)^2 ≤ p.a^2+p.b^2
  low : tick 45056 ≤ p.θ-z
  high : p.θ-z ≤ tick 76800
  enter : tick 8192 ≤ p.θ-z+tick 46080*p.b
  exit : p.θ-z+tick 46080*p.b ≤ tick 13312

structure Outside (F : Fin 8 → Square) : Prop where
  wall : ∀ i, (F i).far ≤ R^2
  outer : ∀ i, i ≠ 0 → i ≠ 7 → 1 ≤ (F i).a^2+(F i).b^2
  t : Tight (mirror (F 0))
  tx : 33/100 ≤ (F 0).a
  u : InnerBounds (F 7)
  angleU : tick (-86016) ≤ (F 7).θ-origin F ∧ (F 7).θ-origin F ≤ tick 64512
  first : Track.First (F 1) (origin F)
  three : Track.Region (Track.fence .three) (F 2) (origin F)
  thick : Track.Thick (F 2)
  four : Track.Four (F 3) (origin F)
  five : Seam.Fifth (F 4) (origin F)
  fifth : FifthBand (F 4) (origin F)
  six : Track.Six (F 5) (origin F)
  seven : Rim.Seven (F 6) (origin F)
  prices : rate*(2-(F 0).a-(F 6).a) ≤ π+(F 0).θ-(F 6).θ ∧
    4*(2-(F 0).a-(F 6).a) ≤ π+(F 0).θ-(F 6).θ
  t2 : Link (F 0) (F 1) 0
  o23 : Link (F 1) (F 2) 38336
  o34 : Link (F 2) (F 3) 38336
  o45 : Link (F 3) (F 4) 38336
  o56 : Link (F 4) (F 5) 38336
  o67 : Link (F 5) (F 6) 38336
  tu : Link (F 0) (F 7) 0
  o4u : Link (F 3) (F 7) 0
  uo5 : Link (F 7) (F 4) 0

end
end ElevenPilot.Clearing
