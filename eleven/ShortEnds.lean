module
public import ShortPin
public import ShortPlus

@[expose] public section
/-! ## Two orientations of the short chain and their common frame -/
namespace ElevenPilot.Short.Align
open Real Twelve Pressure StarterPanel
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {q t u Q S G T : Square} {O : Fin 8 → Square} {s p e d : ℝ} {b c : Bool}

theorem Pin.input (k : Pin G S Q e d) (f : Close G S p)
    (a : d = Q.θ-G.θ) (x : T.a=S.b) (y : T.b=S.a)
    (h : T.θ-Q.θ-π/2=e) : Plus.Input G T Q.θ := by
  have l : Narrow.lowerPrice G Q.θ = -d+lead G := by
    unfold Narrow.lowerPrice lead
    linarith only [a]
  have r : Narrow.upperPrice T Q.θ = e-tail S := by
    unfold Narrow.upperPrice tail
    rw [x,h]
  exact ⟨f.gx,f.gy,f.gy',by rw [x];exact f.w,by rw [x];exact f.w',
    by rw [y];linarith only [f.v],by rw [y];linarith only [f.v'],
    by rw [l,neg_div];exact k.lower,by rw [r];exact k.upper,by rw [l,r];exact k.gap⟩

theorem directPin (h : ThreeCore q t u O s 2 3 3) (hs : s≤R^2)
    (g : Seam.GapInfo q t b c)
    (z : Close (O 7) (face (mirror t) c) (t.θ+axis c-(O 7).θ+π)) :
    b=false ∧ c=true ∧ q.b<45/100 ∧
      Pin (jump (O 7) (-1)) (face (mirror t) c) q
        (t.θ-q.θ+axis b+axis c-π) (q.θ-(O 7).θ+2*π) := by
  obtain ⟨rfl,rfl,k⟩ := direct h hs g z.turn
  have main := Boost.open_ends g h.cycle.1.separated
  have cost := Local.direct h hs z.anchor z.wide z.range
  refine ⟨rfl,rfl,k,pin main k (z.jump (-1)) cost ?_ ?_ ?_ ?_
    (sep_faces h.cycle.1.separated false true)⟩
  · simp only [jump,Int.cast_neg,Int.cast_one]
    ring
  · simp only [axis,Bool.false_eq_true,ite_false,ite_true]
    ring
  · change -(face (mirror t) true).θ = q.θ+π+_
    rw [face_angle]
    simp only [mirror,axis,Bool.false_eq_true,ite_false,ite_true]
    ring
  · exact fun x a f => h.qo 7 x f ((jump_inside _ _ _).mp a)

theorem reversePin (h : ThreeCore q t u O s 2 3 3) (hs : s≤R^2)
    (g : Seam.GapInfo q t b c)
    (z : Close (mirror (O 2)) (face q b) (-q.θ+axis b+(O 2).θ-π)) :
    c=false ∧ b=true ∧ (mirror t).b<45/100 ∧
      Pin (mirror (O 2)) (face q b) (mirror t)
        (t.θ-q.θ+axis b+axis c-π) ((O 2).θ-t.θ) := by
  obtain ⟨rfl,rfl,k⟩ := reverse h hs g z.turn
  have main := (Boost.open_ends g h.cycle.1.separated).swap
  have cost := Local.reverse h hs z.anchor z.wide z.range
  refine ⟨rfl,rfl,k,pin main k z cost ?_ ?_ ?_ ?_ ?_⟩
  · simp only [mirror]
    ring
  · simp only [axis,Bool.false_eq_true,ite_false,ite_true]
    ring
  · change -(face q true).θ = -t.θ+π+_
    rw [face_angle]
    simp only [axis,Bool.false_eq_true,ite_false,ite_true]
    ring
  · exact fun x a f => sep_mirror (h.toOuter 2) x f a
  · have r := sep_mirror (sep_faces h.cycle.1.separated true false)
    rw [show mirror (mirror (face (mirror t) false)) = face (mirror t) false by simp [mirror]] at r
    exact fun x a f => r x f a

theorem strong (h : ThreeCore q t u O s 2 3 3) (hs : s≤R^2)
    (g : Seam.GapInfo q t b c)
    (z : Close (O 7) (face (mirror t) c) (t.θ+axis c-(O 7).θ+π)) :
    |q.θ-(O 7).θ+2*π-lead (O 7)| ≤ 43/10000 ∧
    |t.θ-q.θ+axis b+axis c-π-tail (face (mirror t) c)| ≤ 43/10000 := by
  obtain ⟨rfl,_,_,k⟩ := directPin h hs g z
  have cost := Local.direct h hs z.anchor z.wide z.range
  have e := k.angles cost (by simp only [axis,Bool.false_eq_true,ite_false];ring)
  exact ⟨e.1.trans (by norm_num),e.2.trans (by norm_num)⟩

theorem strong_reverse (h : ThreeCore q t u O s 2 3 3) (hs : s≤R^2)
    (g : Seam.GapInfo q t b c)
    (z : Close (mirror (O 2)) (face q b) (-q.θ+axis b+(O 2).θ-π)) :
    |(O 2).θ-t.θ-lead (mirror (O 2))| ≤ 43/10000 ∧
    |t.θ-q.θ+axis b+axis c-π-tail (face q b)| ≤ 43/10000 := by
  obtain ⟨rfl,_,_,k⟩ := reversePin h hs g z
  have cost := Local.reverse h hs z.anchor z.wide z.range
  have e := k.angles cost (by simp only [axis,Bool.false_eq_true,ite_false];ring)
  exact ⟨e.1.trans (by norm_num),e.2.trans (by norm_num)⟩

end
end ElevenPilot.Short.Align
