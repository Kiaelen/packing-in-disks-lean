module
public import RimEntry
public import ShortLocal
public import ShortSeams

@[expose] public section
/-! ## Endpoint prices in a common eight-site frame -/
namespace ElevenPilot.Clearing
open Real Twelve Pressure StarterPanel
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

structure Prices (F : Fin 8 → Square) : Prop where
  wide : 34/100 ≤ -(F 0).b →
    Short.Wide.cost (F 6).b (-(F 0).b) ≤ π+(F 0).θ-(F 6).θ
  seams : Short.Seams.Range (F 6).b (-(F 0).b) →
    Short.Seams.cost (F 6).b (-(F 0).b) ≤ π+(F 0).θ-(F 6).θ
  sharp : Short.Local.Range (F 6).b (-(F 0).b) →
    Short.Local.cost (F 6).b (-(F 0).b) ≤ π+(F 0).θ-(F 6).θ

variable {q t u S G : Square} {F O : Fin 8 → Square} {s p : ℝ} {b c : Bool}

private theorem buildPrices (h : Outside F) (hg : G=F 6)
    (x : S.a=(F 0).a) (y : S.b= -(F 0).b)
    (a : p=π+(F 0).θ-(F 6).θ)
    (rw : Short.Wide.Anchor G → Short.Wide.Turn S → Short.Wide.cost G.b S.b ≤ p)
    (rs : Short.Wide.Anchor G → Short.Wide.Turn S → Short.Seams.Range G.b S.b →
      Short.Seams.cost G.b S.b ≤ p)
    (rl : Short.Wide.Anchor G → Short.Wide.Turn S → Short.Local.Range G.b S.b →
      Short.Local.cost G.b S.b ≤ p) : Prices F := by
  subst G
  have z : Short.Wide.Anchor (F 6) := ⟨h.seven.x,h.seven.y,h.seven.Y⟩
  have turn (hw : 34/100 ≤ -(F 0).b) : Short.Wide.Turn S :=
    ⟨by rw [x];linarith only [h.tx], by rwa [y],
     by rw [x];exact h.t.X, by rw [y];exact h.t.Y⟩
  constructor
  · intro k
    rw [←y,←a]
    exact rw z (turn k)
  · intro k
    rw [←y,←a]
    exact rs z (turn (by linarith only [k.c])) (by rw [y];exact k)
  · intro k
    rw [←y,←a]
    exact rl z (turn (by linarith only [k.c])) (by rw [y];exact k)

theorem pricesFront (h : ThreeCore q t u O s 2 3 3) (hs : s≤R^2)
    (d : Outside (front t u O c)) : Prices (front t u O c) := by
  refine buildPrices (G:=O 7) (S:=Pressure.face (mirror t) c)
    (p:=t.θ+axis c-(O 7).θ+π) d rfl rfl ?_ ?_
    (Short.Wide.direct h hs) (Short.Seams.direct h hs) (Short.Local.direct h hs)
  · change _ = -(-(Pressure.face (mirror t) c).b)
    rw [neg_neg]
  · change _ = π+ -(Pressure.face (mirror t) c).θ-(O 7).θ
    rw [face_angle]
    simp only [mirror]
    ring

theorem pricesBack (h : ThreeCore q t u O s 2 3 3) (hs : s≤R^2)
    (d : Outside (back q u O b)) : Prices (back q u O b) := by
  refine buildPrices (G:=mirror (O 2)) (S:=Pressure.face q b)
    (p:= -q.θ+axis b+(O 2).θ-π) d rfl rfl ?_ ?_
    (Short.Wide.reverse h hs) (Short.Seams.reverse h hs) (Short.Local.reverse h hs)
  · change _ = -(-(Pressure.face q b).b)
    rw [neg_neg]
  · change _ = π+ -(jump (Pressure.face q b) 1).θ- -(O 2).θ
    simp only [jump,face_angle,Int.cast_one]
    ring

end
end ElevenPilot.Clearing
