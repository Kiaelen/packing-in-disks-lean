module
public import RimNearCore
@[expose] public section

/-! ## Apply the narrow-chart price to either orientation -/
namespace ElevenPilot.Clearing
open Real Twelve Pressure
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

variable {q t u : Square} {O : Fin 8 → Square} {s : ℝ} {b c : Bool}

private theorem faces (h : ThreeCore q t u O s 2 3 3) (g : Seam.GapInfo q t b c) :
    Aimed (jump q 1) (jump (Pressure.face q b) 1) ∧
    Aimed t (mirror (Pressure.face (mirror t) c)) := by
  have ha := Aimed.orient (mirror t) c h.cycle.1.right.large (by linarith only [g.right.x])
  exact ⟨(Aimed.orient q b h.cycle.1.left.large (by linarith only [g.left.x])).lift 1,
    by simpa only [double] using ha.reflected⟩

theorem carrierFront (h : ThreeCore q t u O s 2 3 3) (g : Seam.GapInfo q t b c) :
    Carrier (jump (Pressure.face q b) 1) (front t u O c) := by
  let T := mirror (Pressure.face (mirror t) c)
  let Q := jump (Pressure.face q b) 1
  obtain ⟨aQ,aT⟩ := faces h g
  have e : Boost.Ends Q (mirror T) (π+T.θ-Q.θ) := by
    rw [show π+T.θ-Q.θ=t.θ-q.θ+axis b+axis c-π by
      simp [T,Q,jump,mirror,face_angle]; ring]
    unfold T
    rw [double]
    exact (Boost.open_ends g h.cycle.1.separated).lift 1
  refine ⟨e,?_,?_,?_⟩
  · intro p x y
    exact h.cycle.1.separated p ((jump_inside q 1 p).mp ((aQ.inside p).mp x))
      ((aT.inside p).mp y)
  · intro p x y
    exact h.cycle.2.2.separated p y ((aQ.inside p).mp x)
  · intro p x y
    exact h.qo 7 p ((jump_inside q 1 p).mp ((aQ.inside p).mp y)) x

theorem carrierBack (h : ThreeCore q t u O s 2 3 3) (g : Seam.GapInfo q t b c) :
    Carrier (Pressure.face (mirror t) c) (back q u O b) := by
  let T := mirror (jump (Pressure.face q b) 1)
  let Q := Pressure.face (mirror t) c
  obtain ⟨aQ,aT⟩ := faces h g
  have e : Boost.Ends Q (mirror T) (π+T.θ-Q.θ) := by
    rw [show π+T.θ-Q.θ=t.θ-q.θ+axis b+axis c-π by
      simp [T,Q,jump,mirror,face_angle]; ring]
    unfold T
    rw [double]
    exact ((Boost.open_ends g h.cycle.1.separated).lift 1).swap
  have aq : Aimed (mirror t) Q := by simpa only [double] using aT.reflected
  refine ⟨e,?_,?_,?_⟩
  · intro p x y
    have d : ∀ p, t.inside p → ¬(jump q 1).inside p := by
      intro p z w
      exact h.cycle.1.separated p ((jump_inside q 1 p).mp w) z
    exact sep_mirror d p ((aq.inside p).mp x) ((aQ.reflected.inside p).mp y)
  · intro p x y
    exact sep_mirror h.cycle.2.1.separated p ((aq.inside p).mp x) y
  · intro p x y
    exact sep_mirror (h.toOuter 2) p ((aq.inside p).mp y) x

theorem lowFront (h : ThreeCore q t u O s 2 3 3) (g : Seam.GapInfo q t b c)
    (p : Outside (front t u O c)) (d : Close (front t u O c)) :
    Low (front t u O c) (133/100) := (carrierFront h g).cheap p d

theorem lowBack (h : ThreeCore q t u O s 2 3 3) (g : Seam.GapInfo q t b c)
    (p : Outside (back q u O b)) (d : Close (back q u O b)) :
    Low (back q u O b) (133/100) := (carrierBack h g).cheap p d

end
end ElevenPilot.Clearing
