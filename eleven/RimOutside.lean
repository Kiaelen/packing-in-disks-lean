module
public import RimAssemble
@[expose] public section

/-!
# The eight-site input to the central chart

There is no re-centering of the local angles. The only changes of frame
are exact quarter turns, the full turn on the second endpoint of the
long band, and an optional reflection of the entire configuration.
-/
namespace ElevenPilot.Clearing
open Real Twelve Pressure Pressure.Rim Pressure.Rim.Track StarterPanel
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192

variable {q t u : Square} {O : Fin 8 → Square} {s : ℝ} {b c : Bool}

private theorem leads (g : Seam.GapInfo q t b c) :
    Lead (Ledger.price Soft233.table.terms) t (Seam.fee (mirror t) c) ∧
    Lead (Ledger.price Soft233.table.terms) (mirror (jump q 1)) (Seam.fee q b) ∧
    π ≤ t.θ+Seam.fee (mirror t) c+((mirror (jump q 1)).θ+Seam.fee q b)+tick 167840 := by
  refine ⟨g.right.lead_forward (-850000),?_,?_⟩
  · unfold Seam.fee
    rw [← show (Pressure.face (jump q 1) b).a=(Pressure.face q b).a by cases b <;> rfl]
    exact (g.left.lift 1).lead (-850000)
  · have hd := g.cost.1
    norm_num [mirror,jump,Seam.residual,rate,tick,turnUnit] at hd ⊢
    linarith only [hd]

private theorem aimed (h : ThreeCore q t u O s 2 3 3) (g : Seam.GapInfo q t b c) :
    Aimed (jump q 1) (jump (Pressure.face q b) 1) ∧
    Aimed (mirror t) (Pressure.face (mirror t) c) := by
  exact ⟨(Aimed.orient q b h.cycle.1.left.large (by linarith only [g.left.x])).lift 1,
    Aimed.orient (mirror t) c h.cycle.1.right.large (by linarith only [g.right.x])⟩

private theorem reverseClock (q : Square) (b : Bool) :
    (mirror (jump q 1)).θ+Seam.fee q b=reverseTime q b := by
  simp [reverseTime,mirror,jump]; ring

theorem outsideFront (h : ThreeCore q t u O s 2 3 3) (hs : s ≤ R^2)
    (g : Seam.GapInfo q t b c)
    (p : Strip u (O 2) (O 3) (O 4) (O 5) (O 6) (O 7) (Seam.time t c) (reverseTime q b)) :
    Outside (front t u O c) := by
  let H : Band t (jump q 1) 6 := h.tqBand hs
  let T := mirror (Pressure.face (mirror t) c)
  let Q := jump (Pressure.face q b) 1
  obtain ⟨ht,hq,hd⟩ := leads g
  obtain ⟨aQ,aT'⟩ := aimed h g
  have aT : Aimed t T := by simpa only [double] using aT'.reflected
  have ends : Boost.Ends Q (mirror T) (π+T.θ-Q.θ) := by
    rw [show π+T.θ-Q.θ=t.θ-q.θ+axis b+axis c-π by
      simp [T,Q,jump,mirror,face_angle]; ring]
    unfold T
    rw [double]
    exact (Boost.open_ends g h.cycle.1.separated).lift 1
  have clock : t.θ+Seam.fee (mirror t) c=T.θ+rate*(T.a+1/2) := by
    simp only [T,mirror,face_angle,Seam.fee]
    ring
  have h₀ : H.site 0=O 2 := jump_zero (O 2)
  have h₁ : H.site 1=O 3 := jump_zero (O 3)
  have h₂ : H.site 2=O 4 := jump_zero (O 4)
  have h₃ : H.site 3=O 5 := jump_zero (O 5)
  have h₄ : H.site 4=O 6 := jump_zero (O 6)
  have h₅ : H.site 5=O 7 := jump_zero (O 7)
  have tu := Link.zero h.cycle.2.1.separated h.cycle.2.1.ordered
  have lu : Link (H.site 2) u 0 := by
    rw [h₂]
    exact Link.zero (fun z x y => h.uo 4 z y x) ((h.beforeU 4).mpr (by decide)).le
  have a := assemble (v:=reverseTime q b) H ht hq hd aT aQ ends clock (h.farT.trans hs)
    (h.farU.trans hs) (h.bounds hs).2.2 tu lu (by rw [h₀,h₁,h₂,h₃,h₄,h₅]; exact p)
  rw [h₀,h₁,h₂,h₃,h₄,h₅] at a
  exact a

theorem outsideBack (h : ThreeCore q t u O s 2 3 3) (hs : s ≤ R^2)
    (g : Seam.GapInfo q t b c)
    (p : Strip (mirror u) (mirror (O 7)) (mirror (O 6)) (mirror (O 5)) (mirror (O 4))
      (mirror (O 3)) (mirror (O 2)) (reverseTime q b) (Seam.time t c)) :
    Outside (back q u O b) := by
  let H : Band t (jump q 1) 6 := h.tqBand hs
  let T := mirror (jump (Pressure.face q b) 1)
  let Q := Pressure.face (mirror t) c
  obtain ⟨hr,ht,hd⟩ := leads g
  obtain ⟨aT',aQ⟩ := aimed h g
  have aT : Aimed (mirror (jump q 1)) T := aT'.reflected
  have hq : Lead (Ledger.price Soft233.table.terms) (mirror (mirror t))
      (Seam.fee (mirror t) c) := by rw [double]; exact hr
  have ends : Boost.Ends Q (mirror T) (π+T.θ-Q.θ) := by
    rw [show π+T.θ-Q.θ=t.θ-q.θ+axis b+axis c-π by
      simp [T,Q,jump,mirror,face_angle]; ring]
    unfold T
    rw [double]
    exact ((Boost.open_ends g h.cycle.1.separated).lift 1).swap
  have clock : (mirror (jump q 1)).θ+Seam.fee q b=T.θ+rate*(T.a+1/2) := by
    simp only [T,mirror,jump,face_angle,Seam.fee]
    ring
  have h₀ : H.reflect.site 0=mirror (O 7) := congrArg mirror (jump_zero (O 7))
  have h₁ : H.reflect.site 1=mirror (O 6) := congrArg mirror (jump_zero (O 6))
  have h₂ : H.reflect.site 2=mirror (O 5) := congrArg mirror (jump_zero (O 5))
  have h₃ : H.reflect.site 3=mirror (O 4) := congrArg mirror (jump_zero (O 4))
  have h₄ : H.reflect.site 4=mirror (O 3) := congrArg mirror (jump_zero (O 3))
  have h₅ : H.reflect.site 5=mirror (O 2) := congrArg mirror (jump_zero (O 2))
  have tu := (Link.zero h.cycle.2.2.separated h.cycle.2.2.ordered).reflect
  have lu : Link (H.reflect.site 2) (mirror u) 0 := by
    rw [h₂]
    exact (Link.zero (h.uo 5) (not_lt.mp fun v =>
      absurd ((h.beforeU 5).mp v) (by decide))).reflect
  have wallT : (mirror (jump q 1)).far ≤ R^2 := by
    simpa only [mirror,jump,Square.far,abs_neg] using h.farQ.trans hs
  have wallU : (mirror u).far ≤ R^2 := by
    simpa only [mirror,Square.far,abs_neg] using h.farU.trans hs
  have a := assemble (v:=Seam.time t c) H.reflect ht hq (by rw [double]; linarith only [hd])
    aT aQ ends clock wallT wallU (reflected_bounds (h.bounds hs).2.2) tu lu
    (by rw [h₀,h₁,h₂,h₃,h₄,h₅,reverseClock]; exact p)
  rw [h₀,h₁,h₂,h₃,h₄,h₅] at a
  exact a

theorem outside (h : ThreeCore q t u O s 2 3 3) (hs : s ≤ R^2)
    (g : Seam.GapInfo q t b c) : Outside (front t u O c) ∨ Outside (back q u O b) :=
  (whole h hs g).imp (outsideFront h hs g) (outsideBack h hs g)

theorem restriction (h : ThreeCore q t u O s 2 3 3) (hs : s ≤ R^2) :
    ∃ b c, Seam.GapInfo q t b c ∧ (Outside (front t u O c) ∨ Outside (back q u O b)) := by
  obtain ⟨b,c,g,p⟩ := Track.restriction h hs
  exact ⟨b,c,g,p.imp (outsideFront h hs g) (outsideBack h hs g)⟩

end
end ElevenPilot.Clearing
