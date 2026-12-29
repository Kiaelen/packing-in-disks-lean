module
public import BadgeSlope
public import Pressure224Center
@[expose] public section

/-! ## Angular budget in the reflected or direct chart -/
namespace ElevenPilot.Badge
open Real Twelve ElevenOuter Pressure
noncomputable section
set_option maxHeartbeats 2400000

variable {q t u : Square} {b c : Bool}

theorem balance {f : ℝ → ℝ} {target z w v r : ℝ} (S : Pressure.Scheme f target)
    (h : Ridge q t u b c)
    (ht : Lead f t z) (hu : S.Entry u w)
    (hq : S.Entry (mirror (jump q 1)) v) (hr : Lead f (mirror (jump t 1)) r) :
    z+w+v+r+(u.θ-q.θ)+2*target ≤ 6*π := by
  let A := h.leftPath
  let B := h.rightPath
  obtain ⟨a,k,e⟩ := A.split_line 3 4 (by decide)
  obtain ⟨x,y,hx,hy,hz⟩ := S.cover k e.height
  have left := S.share_entry A B h.common₀.symm ht hu e.exit hx
  have he : A.reflect.site 0 = B.reflect.site 2 :=
    congrArg mirror h.common₃
  have out : Outgoing (B.reflect.site 3) (π-a) (-k) := by
    change Outgoing (mirror (h.rightPath.site 2)) _ _
    rw [←h.common₂]
    exact e.enter.mirror
  have right := S.share_entry B.reflect A.reflect he hr hq out hy
  simp only [mirror,jump,Int.cast_one,one_mul] at right
  linarith only [left,right,hz]

theorem nominal_pair (h : Ridge q t u b c) :
    0 ≤ u.θ-t.θ+axis (!b)+axis c-π+
      rate*((face t (!b)).a+(face (mirror u) c).a-1) := by
  linarith only [sat_price h.tu h.second.toRegular h.third.toRegular h.other]

theorem Ridge.budget {v : ℝ} (h : Ridge q t u b c)
    (hq : Pressure224.certified.Entry (mirror (jump q 1)) v) :
    t.θ-q.θ+axis b-π+rate*((face (mirror t) b).a-1/2)+v+200*turnUnit ≤ rate := by
  have x := balance Pressure224.certified h (h.first.lead_forward 167940)
    (Pressure224.certified.entry h.rightPath.left (h.third.lead_forward 167940))
    hq ((h.second.lift 1).lead 167940)
  have eq : (face (jump t 1) (!b)).a=(face t (!b)).a := by cases b <;> rfl
  rw [eq] at x
  have y := nominal_pair h
  unfold rate tick at *
  push_cast at x y ⊢
  have hp : 184320*turnUnit = π := by unfold turnUnit; ring
  linarith only [x,y,hp]

theorem Ridge.central (h : Ridge q t u b c) :
    t.θ-q.θ+axis b-π+rate*((face (mirror t) b).a-1/2)+beta q.a (-q.b)+
      tick 112100 ≤ rate := by
  have p := h.budget (Pressure224.center _)
  change t.θ-q.θ+axis b-π+rate*((face (mirror t) b).a-1/2)+beta q.a (-q.b)+
      tick 112100 ≤ rate
  simp only [mirror,jump] at p ⊢
  unfold tick at p ⊢
  push_cast at p ⊢
  linarith only [p]

theorem Ridge.low_sum (h : Ridge q t u b c) (hy : 9/100 ≤ q.b) :
    q.a+q.b < 3/4 := by
  by_contra! hz
  have hq : Tight (face q false) := by
    change Tight q
    exact ⟨⟨by linarith only [h.x],hy,by linarith only [h.iq.high],by linarith only [h.Y],
      .inl hz⟩,.inl (by linarith only [hz]),by linarith only [h.iq.high,h.Y],retreat hz⟩
  have p := h.budget (Pressure224.certified.entry h.leftPath.reflect.left ((hq.lift 1).lead 167940))
  change t.θ-q.θ+axis b-π+rate*((face (mirror t) b).a-1/2)+(0+rate*(q.a+1/2))+
    200*turnUnit ≤ rate at p
  linarith only [p,turnUnit_pos,h.axial.stable hz hy]

end
end ElevenPilot.Badge
