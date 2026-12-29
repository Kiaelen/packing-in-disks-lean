module
public import RimChartLabels
@[expose] public section

/-!
# From the long-band boxes and short-sector inequalities to local rigidity

The inputs refer only to the eight sites of the linear problem. The two
short-sector proofs select the remaining side choices and control the
rotation of the whole packing. The angle correction is paid just once.
-/
namespace ElevenPilot.Clearing
open Real Twelve ElevenRoot Quadratic Pressure StarterPanel
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

abbrev ShortInput (F : Fin 8 → Square) :=
  Short.Align.Close (F 6) (mirror (F 0)) (π+(F 0).θ-(F 6).θ)

variable {q t u : Square} {O : Fin 8 → Square} {s : ℝ} {b c : Bool} {x : Vec 26}

theorem chartFront (h : ThreeCore q t u O s 2 3 3) (hs : s ≤ R^2)
    (g : Seam.GapInfo q t b c) (f : Simple (front t u O c))
    (z : ShortInput (front t u O c)) (he : Enclosed x) :
    WithinChart x (realized false q t u O) := by
  have k : Short.Align.Close (O 7) (face (mirror t) c) (t.θ+axis c-(O 7).θ+π) := by
    change Short.Align.Close (O 7) (mirror (mirror (face (mirror t) c)))
      (π+ -(face (mirror t) c).θ-(O 7).θ) at z
    rw [double,face_angle,show π+ -((mirror t).θ-axis c)-(O 7).θ =
      t.θ+axis c-(O 7).θ+π by simp only [mirror];ring] at z
    exact z
  have a := (Short.Align.strong h hs g k).1
  obtain ⟨_,rfl,_,hx,_,_,h₀,h₁⟩ := Short.Align.finish h hs g k
  exact Chart.within he (Chart.direct h f) f a hx h₀ h₁

theorem chartBack (h : ThreeCore q t u O s 2 3 3) (hs : s ≤ R^2)
    (g : Seam.GapInfo q t b c) (f : Simple (back q u O b))
    (z : ShortInput (back q u O b)) (he : Enclosed x) :
    WithinChart x (realized true q t u O) := by
  have k : Short.Align.Close (mirror (O 2)) (face q b) (-q.θ+axis b+(O 2).θ-π) := by
    change Short.Align.Close (mirror (O 2)) (mirror (mirror (jump (face q b) 1)))
      (π+ -(jump (face q b) 1).θ- -(O 2).θ) at z
    rw [double,show π+ -(jump (face q b) 1).θ- -(O 2).θ =
      -q.θ+axis b+(O 2).θ-π by simp [jump,face_angle];ring] at z
    exact ⟨z.gx,z.gx',z.gy,z.gy',z.v,z.v',z.w,z.w',z.gap,z.low,z.high⟩
  have a := (Short.Align.strong_reverse h hs g k).1
  obtain ⟨_,rfl,_,hx,_,_,h₀,h₁⟩ := Short.Align.finish_reverse h hs g k
  exact Chart.within he (Chart.reverse h f) f a hx h₀ h₁

end
end ElevenPilot.Clearing
