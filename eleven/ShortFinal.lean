module
public import ShortEnds
public import ShortPlusPaths

@[expose] public section

/-! ## Localization of both outer centers and turns in the short sector

The first frame is selected by geometry. In the direct case the two
outer centers, measured relative to the first inner angle, are close
to (0.640433,1.397530) and (-0.359567,1.540184). The bounds are
0.031 for each coordinate and 0.0312 for each angular sine. In the
reflected case the same estimates hold in reverse order.
-/
namespace ElevenPilot.Short.Align
open Real Twelve Pressure StarterPanel
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {q t u : Square} {O : Fin 8 → Square} {s : ℝ} {b c : Bool}

theorem finish (h : ThreeCore q t u O s 2 3 3) (hs : s≤R^2)
    (g : Seam.GapInfo q t b c)
    (z : Close (O 7) (face (mirror t) c) (t.θ+axis c-(O 7).θ+π)) :
    b=false ∧ c=true ∧ q.b<45/100 ∧ |q.a-52377/100000|≤5/1000 ∧
    |t.θ-q.θ+axis b+axis c-π|≤22/1000 ∧ |q.θ-(O 7).θ+2*π|≤26/1000 ∧
    Relaxed.Near Plus.bStar (O 0) q.θ ∧ Relaxed.Near Plus.cStar (O 1) q.θ := by
  obtain ⟨rfl,rfl,k,p⟩ := directPin h hs g z
  have path := short_path h hs (c:=true) (by linarith only [z.w])
  have init : Plus.Input (jump (O 7) (-1)) (finalFrame t true) q.θ := by
    refine p.input (z.jump (-1)) ?_ (frame_x t true) (frame_y t true) ?_
    · simp only [jump,Int.cast_neg,Int.cast_one]
      ring
    · rw [frame_angle]
      simp only [axis,Bool.false_eq_true,ite_false,ite_true]
      ring
  exact ⟨rfl,rfl,k,p.x,p.tilt,p.turn,
    Plus.locate Plus.abValid Plus.bcValid Plus.ctValid path init⟩

theorem finish_reverse (h : ThreeCore q t u O s 2 3 3) (hs : s≤R^2)
    (g : Seam.GapInfo q t b c)
    (z : Close (mirror (O 2)) (face q b) (-q.θ+axis b+(O 2).θ-π)) :
    c=false ∧ b=true ∧ (mirror t).b<45/100 ∧ |t.a-52377/100000|≤5/1000 ∧
    |t.θ-q.θ+axis b+axis c-π|≤22/1000 ∧ |(O 2).θ-t.θ|≤26/1000 ∧
    Relaxed.Near Plus.bStar (mirror (O 1)) (mirror t).θ ∧
    Relaxed.Near Plus.cStar (mirror (O 0)) (mirror t).θ := by
  obtain ⟨rfl,rfl,k,p⟩ := reversePin h hs g z
  have path := short_reverse h hs (b:=true) (by linarith only [z.w])
  have m : mirror (mirror q)=q := by simp [mirror]
  have init : Plus.Input (mirror (O 2)) (finalFrame (mirror q) true) (mirror t).θ := by
    refine p.input z ?_ (by rw [frame_x,m]) (by rw [frame_y,m]) ?_
    · simp only [mirror]
      ring
    · rw [frame_angle]
      simp only [mirror,axis,Bool.false_eq_true,ite_false,ite_true]
      ring
  exact ⟨rfl,rfl,k,p.x,p.tilt,p.turn,
    Plus.locate Plus.abValid Plus.bcValid Plus.ctValid path init⟩

end
end ElevenPilot.Short.Align
