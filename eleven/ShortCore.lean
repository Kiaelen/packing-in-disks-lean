module
public import ShortNarrow
public import PressureSAT
public import ElevenGap

@[expose] public section

/-! ## Lift the two interior turns of the short chain

On reversal we read the same list of outer squares in the opposite
order. In either direction the final frame has positive coordinates
(w,v) and angle θ_eff − π/2.
-/
namespace ElevenPilot.Short
open Twelve Real Pressure
noncomputable section
set_option maxHeartbeats 3500000

def finalFrame (t : Square) (c : Bool) : Square := if c then t else Three.turn t

variable {q t u : Square} {O : Fin 8 → Square} {s : ℝ}

theorem frame_x (t : Square) (c : Bool) :
    (finalFrame t c).a=(face (mirror t) c).b := by cases c <;> rfl

theorem frame_y (t : Square) (c : Bool) :
    (finalFrame t c).b=(face (mirror t) c).a := by
  cases c <;> simp [finalFrame,face,Three.turn,mirror]

theorem frame_angle (t : Square) (c : Bool) :
    (finalFrame t c).θ=t.θ+axis c-π/2 := by
  cases c <;> simp [finalFrame,Three.turn,axis]

theorem frame_inner (it : Inner t) (c : Bool) : Inner (finalFrame t c) := by
  cases c
  · simpa only [Inner,d2,finalFrame,Three.turn,Bool.false_eq_true,ite_false,neg_sq,add_comm] using it
  · exact it

theorem frame_inside (t : Square) (c : Bool) (z : Point) :
    (finalFrame t c).inside z ↔ t.inside z := by
  cases c
  · exact Three.turn_inside t z
  · rfl

theorem frame_direction (nt : Normalized t) {c : Bool} (hx : 0<(face (mirror t) c).b) :
    direction (finalFrame t c)=direction t := by
  cases c
  · change 0 < -t.b at hx
    have k : 0 < -t.b/t.a := div_pos hx nt.large
    have h := arctan_inv_of_pos k
    rw [inv_div,neg_div,arctan_neg] at h
    change t.θ-π/2+arctan (t.a / -t.b)=t.θ+arctan (t.b/t.a)
    linarith only [h]
  · rfl

theorem wall_from (hn : Normalized q) (h : q.far ≤ s) (hs : s≤(221386685/10^8)^2) :
    inWall q := by
  unfold Square.far at h
  rw [abs_of_pos hn.large] at h
  exact h.trans (by norm_num at hs ⊢; exact hs)

theorem inWall.mirror_of (h : inWall q) : inWall (mirror q) := by
  simpa only [inWall,mirror,abs_neg] using h

theorem short_path (h : ThreeCore q t u O s 2 3 3) (hs : s≤(221386685/10^8)^2)
    {c : Bool} (hx : 0<(face (mirror t) c).b) :
    Narrow.Sector (jump (O 7) (-1)) (O 0) (O 1) (finalFrame t c) := by
  have hw (i : Fin 8) := wall_from (h.norm i) (h.farO i) hs
  refine ⟨(h.norm 7).jump (-1),h.norm 0,h.norm 1,h.outer 7,h.outer 0,h.outer 1,
    frame_inner h.cycle.1.innerRight _,hw 7,hw 0,hw 1,?_,h.sep 0 1 (by decide),?_,?_,
    h.ordered (by decide : (0:Fin 8)≤1),?_⟩
  · exact fun z e => h.sep 7 0 (by decide) z ((jump_inside _ _ _).mp e)
  · exact fun z e k => h.toOuter 1 z ((frame_inside _ _ _).mp k) e
  · rw [jump_direction]
    push_cast
    linarith only [(h.range 7).2,(h.range 0).1]
  · rw [frame_direction h.cycle.1.right hx]
    exact ((h.beforeT 1).mpr (by decide)).le

theorem short_reverse (h : ThreeCore q t u O s 2 3 3) (hs : s≤(221386685/10^8)^2)
    {b : Bool} (hx : 0<(face q b).b) :
    Narrow.Sector (mirror (O 2)) (mirror (O 1)) (mirror (O 0)) (finalFrame (mirror q) b) := by
  have hw (i : Fin 8) := (wall_from (h.norm i) (h.farO i) hs).mirror_of
  have hn (i : Fin 8) := norm_mirror (h.norm i)
  have ho (i : Fin 8) : ¬Inner (mirror (O i)) := by
    simpa only [Inner,d2,mirror,neg_sq] using h.outer i
  have hi : Inner (mirror q) := by
    simpa only [Inner,d2,mirror,neg_sq] using h.cycle.1.innerLeft
  have hm : mirror (mirror q)=q := by simp [mirror]
  have k : 0 < (face (mirror (mirror q)) b).b := by rwa [hm]
  refine ⟨hn 2,hn 1,hn 0,ho 2,ho 1,ho 0,frame_inner hi _,hw 2,hw 1,hw 0,
    sep_mirror (h.sep 2 1 (by decide)),sep_mirror (h.sep 1 0 (by decide)),?_,?_,?_,?_⟩
  · exact fun z e g => sep_mirror (h.qo 0) z ((frame_inside _ _ _).mp g) e
  · rw [direction_mirror,direction_mirror,neg_le_neg_iff]
    exact h.ordered (by decide : (1:Fin 8)≤2)
  · rw [direction_mirror,direction_mirror,neg_le_neg_iff]
    exact h.ordered (by decide : (0:Fin 8)≤1)
  · rw [frame_direction (norm_mirror h.cycle.1.left) k,direction_mirror,direction_mirror,
      neg_le_neg_iff]
    exact (h.range 0).1

end
end ElevenPilot.Short
