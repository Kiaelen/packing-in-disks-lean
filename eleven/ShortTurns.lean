module
public import ShortCore
public import ShortEntry
public import BoostEnds

@[expose] public section

/-! ## Determining the two inner orientations

The same two outer centers occur between the inner sites on the
forward and reversed lifts. A turn of the wrong sign would make
their maximum available angular gap smaller than the proven minimum.
-/
namespace ElevenPilot.Short.Align
open Real Twelve Pressure StarterPanel ElevenOuter
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {q t u Q S P T A B C : Square} {O : Fin 8 → Square}
  {b c : Bool} {e s : ℝ}

structure TurnNear (S : Square) : Prop where
  v : 474/1000 ≤ S.a
  v' : S.a ≤ 480/1000
  w : 537/1000 ≤ S.b
  w' : S.b ≤ 5445/10000

theorem fee_limit (h : Boost.Ends Q S e) : e ≤ 51/1000 := by
  have h₀ : tick 2048 ≤ 35/1000 := by
    norm_num [tick,turnUnit]
    linarith only [pi_lt_d20]
  rcases le_total 0 (Q.a+S.a-1) with d|d
  · linarith only [h.used,h₀,mul_nonneg rate_pos.le d]
  linarith only [h.used,h.due,h₀,mul_le_mul_of_nonpos_right rate_bounds.2 d]

theorem cap431 (t : Before C T)
    (a : 537/1000 ≤ T.a) (d : T.a ≤ 5445/10000)
    (x : 474/1000 ≤ T.b) (y : T.b ≤ 480/1000) :
    direction C ≤ T.θ+degrees 431 := by
  have ok : Chord.test ⟨53700,45000,54500,50000⟩ 431 1440 0 false
      0x773c000dfd40071af0014428005887=true := by decide +kernel
  have f : Three.Fits ⟨53700,45000,54500,50000⟩ T := by
    norm_num [Three.Fits]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have u : beta T.a T.b < degrees 1440 := by
    rw [eighth,beta,←arctan_one,arctan_lt_arctan_iff,div_lt_one (by linarith : 0<T.a)]
    linarith
  by_contra! bad
  refine Chord.test_sound t.normal t.inner t.outer (fun z ht hc => t.sep z hc ht)
    f (by linarith only [bad]) ?_ (by simp) ok
  have g := t.order
  unfold direction at g ⊢
  linarith only [g,u]

theorem transverse (z : Boost.Ends Q S e) (l : Narrow.Sector A B C T)
    (r : Before (mirror B) P) (x : TurnNear S)
    (xp : P.a=Q.b) (yp : P.b=Q.a) (xt : T.a=S.b) (yt : T.b=S.a)
    (angle : T.θ+P.θ=e) : Q.b < 45/100 := by
  have p := fee_limit z
  have g := outer_gap_strong l.nb l.nc l.ob l.oc l.sbc l.dbc
  have v := cap431 (show Before C T from ⟨l.nc,l.oc,l.it,l.sct,l.dct⟩)
    (xt.symm ▸ x.w) (xt.symm ▸ x.w') (yt.symm ▸ x.v) (yt.symm ▸ x.v')
  by_contra! k
  have u : EndRange P := by
    rw [←xp] at k
    exact ⟨by linarith only [k],by rw [xp];exact z.start.Y,
      by rw [yp];linarith only [z.short.2.2.1],by rw [yp];exact z.start.X⟩
  have d := r.cap21 u (by rw [xp];exact k)
  rw [direction_mirror] at d
  unfold degrees Three.unit at v d
  push_cast at v d
  linarith only [p,g,v,d,angle,pi_gt_d20]

theorem prior_of (h : Narrow.Sector A B C T) : Before C T :=
  ⟨h.nc,h.oc,h.it,h.sct,h.dct⟩

theorem axis_of (h : Normalized q) (p : (face q b).b < (face q b).a) : b=false := by
  cases b
  · rfl
  change q.a < -q.b at p
  linarith only [p,h.folded,neg_le_abs q.b]

theorem swapped_of (h : Normalized q) (p : (face q b).a < (face q b).b) : b=true := by
  cases b
  · change q.a < q.b at p
    linarith only [p,h.folded,le_abs_self q.b]
  · rfl

theorem signs (h : Normalized q) (p : Normalized t)
    (z : Boost.Ends (face q b) (face (mirror t) c) e)
    (k : TurnNear (face (mirror t) c)) (u : (face q b).b < 45/100) :
    b=false ∧ c=true := by
  exact ⟨axis_of h (by linarith only [u,z.short.1,k.v']),
    swapped_of (norm_mirror p) (by linarith only [k.v',k.w])⟩

theorem direct (h : ThreeCore q t u O s 2 3 3) (hs : s≤R^2)
    (g : Seam.GapInfo q t b c) (x : TurnNear (face (mirror t) c)) :
    b=false ∧ c=true ∧ q.b<45/100 := by
  have z := Boost.open_ends g h.cycle.1.separated
  have r := short_reverse h hs (b:=b) (by linarith only [g.left.y])
  have l := short_path h hs (c:=c) (by linarith only [g.right.y])
  have hm : mirror (mirror q)=q := by simp [mirror]
  have k := transverse z l (prior_of r) x
    (by rw [frame_x,hm]) (by rw [frame_y,hm]) (frame_x _ _) (frame_y _ _)
    (by rw [frame_angle,frame_angle]; unfold mirror; ring)
  obtain ⟨a,d⟩ := signs h.cycle.1.left h.cycle.1.right z x k
  exact ⟨a,d,by rw [a] at k;exact k⟩

theorem reverse (h : ThreeCore q t u O s 2 3 3) (hs : s≤R^2)
    (g : Seam.GapInfo q t b c) (x : TurnNear (face q b)) :
    c=false ∧ b=true ∧ (mirror t).b<45/100 := by
  have z := (Boost.open_ends g h.cycle.1.separated).swap
  have r := short_reverse h hs (b:=b) (by linarith only [g.left.y])
  have l := short_path h hs (c:=c) (by linarith only [g.right.y])
  have hm : mirror (mirror q)=q := by simp [mirror]
  have p : Before (mirror (mirror (O 1))) (finalFrame t c) := by
    rw [show mirror (mirror (O 1)) = O 1 by simp [mirror]]
    exact prior_of l
  have k := transverse z r p x (frame_x _ _) (frame_y _ _)
    (by rw [frame_x,hm]) (by rw [frame_y,hm])
    (by rw [frame_angle,frame_angle]; unfold mirror; ring)
  have a := axis_of (norm_mirror h.cycle.1.right) (b:=c)
    (by linarith only [k,z.short.1,x.v'])
  have d := swapped_of h.cycle.1.left (b:=b) (by linarith only [x.v',x.w])
  exact ⟨a,d,by rw [a] at k;exact k⟩

end
end ElevenPilot.Short.Align
