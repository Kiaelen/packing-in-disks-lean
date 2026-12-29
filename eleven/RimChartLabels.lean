module
public import RimChartSeats
@[expose] public section

/-! ## Remove the local quarter turns and restore the original numbering -/
namespace ElevenPilot.Clearing.Chart
open Real Twelve ElevenRoot Quadratic Pressure Pressure.Rim
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

variable {q t u o : Square} {O : Fin 8 → Square} {s : ℝ} {F : Fin 8 → Square}

private theorem keep₃ (h : Simple F) (n : Normalized o) (f : F 2=Track.positive o) :
    F 2=o := by
  obtain ⟨a,b,_⟩ := h 2
  rw [f] at a b ⊢
  change |(Track.positive o).a-val 1474062| ≤ 5/1000 at a
  change |(Track.positive o).b-val 502141| ≤ 5/1000 at b
  by_cases ho : o.b < 0
  · norm_num [Track.positive,ho,val,Three.turn] at a b
    linarith only [abs_le.mp a,abs_le.mp b,(abs_le.mp n.folded).1]
  · simp [Track.positive,ho]

private theorem keep₅ (h : Simple F) (n : Normalized o) (f : F 4=Seam.fifth o) :
    F 4=o := by
  obtain ⟨a,b,_⟩ := h 4
  rw [f] at a b ⊢
  change |(Seam.fifth o).a-val 1128253| ≤ 5/1000 at a
  change |(Seam.fifth o).b-val (-1000000)| ≤ 5/1000 at b
  by_cases ho : o.b ≤ 0
  · simp [Seam.fifth,Seam.face,ho]
  · norm_num [Seam.fifth,Seam.face,ho,val] at a b
    linarith only [abs_le.mp a,abs_le.mp b,(abs_le.mp n.folded).2]

private def switched (t : Square) := Square.mk t.b (-t.a) (t.θ+π/2)

private theorem axis_left (t : Square) (a : ℝ) :
    anchorTile (switched t) a=orient (anchorTile t a) 1 := by
  simp only [anchorTile,switched,orient,show t.θ+π/2-a=t.θ-a+π/2 by ring,
    cos_add_pi_div_two,sin_add_pi_div_two]
  congr 1 <;> ring

private theorem period (q : Square) (a : ℝ) :
    anchorTile q (a+2*π)=anchorTile q a := by
  simp only [anchorTile,show q.θ-(a+2*π)=q.θ-a-2*π by ring,cos_sub_two_pi,sin_sub_two_pi]

theorem direct (h : ThreeCore q t u O s 2 3 3) (b : Simple (front t u O true)) :
    Seats (seated false q t u O) (front t u O true) (q.θ-(O 7).θ+2*π) := by
  refine ⟨?_,?_,rfl,?_,rfl,?_,rfl,rfl,rfl⟩
  · intro x
    change anchorTile x ((O 7).θ+(q.θ-(O 7).θ+2*π)-π)=anchorTile x (q.θ-π)
    rw [show (O 7).θ+(q.θ-(O 7).θ+2*π)-π=q.θ-π+2*π by ring,period]
  · intro a
    change anchorTile (mirror (face (mirror t) true)) a=orient (anchorTile t a) 1
    rw [show mirror (face (mirror t) true)=switched t by
      simp [mirror,face,Three.turn,switched];ring,axis_left]
  · exact keep₃ b (h.norm 3) rfl
  · exact keep₅ b (h.norm 5) rfl

theorem reverse (h : ThreeCore q t u O s 2 3 3) (b : Simple (back q u O true)) :
    Seats (seated true q t u O) (back q u O true) ((O 2).θ-t.θ) := by
  refine ⟨?_,?_,rfl,?_,rfl,?_,rfl,rfl,rfl⟩
  · intro x
    change anchorTile x (-(O 2).θ+((O 2).θ-t.θ)-π)=anchorTile x (-t.θ-π)
    rw [show -(O 2).θ+((O 2).θ-t.θ)-π=-t.θ-π by ring]
  · intro a
    change anchorTile (mirror (jump (face q true) 1)) a=orient (anchorTile (mirror q) a) 1
    rw [←axis_left,←period (switched (mirror q)) a]
    simp only [anchorTile,mirror,face,switched,jump,ite_true,Three.turn,Int.cast_one]
    rw [show -(q.θ-π/2+1*(2*π))-a= -q.θ+π/2-(a+2*π) by ring]
  · exact keep₃ b (norm_mirror (h.norm 6)) rfl
  · exact keep₅ b (norm_mirror (h.norm 4)) rfl

end
end ElevenPilot.Clearing.Chart
