module
public import RimEntry
@[expose] public section

/-! ## Change the distinguished side of a square without shifting its lifted direction -/
namespace ElevenPilot.Clearing
open Real Twelve Pressure Pressure.Rim StarterPanel
noncomputable section
set_option maxHeartbeats 1800000

structure Aimed (q t : Square) : Prop where
  far : t.far = q.far
  radial : t.a^2+t.b^2=q.a^2+q.b^2
  dir : direction t=direction q
  inside : ∀ p, t.inside p ↔ q.inside p

variable {q t o p : Square} {d : ℤ}

theorem double (o : Square) : mirror (mirror o)=o := by simp [mirror]

theorem Aimed.refl (q : Square) : Aimed q q := ⟨rfl,rfl,rfl,fun _ => Iff.rfl⟩

theorem Aimed.symm (h : Aimed q t) : Aimed t q :=
  ⟨h.far.symm,h.radial.symm,h.dir.symm,fun p => (h.inside p).symm⟩

theorem Aimed.reflected (h : Aimed q t) : Aimed (mirror q) (mirror t) := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [mirror,Square.far,abs_neg] using h.far
  · simpa only [mirror,neg_sq] using h.radial
  · rw [direction_mirror,direction_mirror,h.dir]
  · intro p
    rw [mirror_inside,mirror_inside]
    exact h.inside _

theorem Aimed.lift (h : Aimed q t) (k : ℤ) : Aimed (jump q k) (jump t k) := by
  refine ⟨h.far,h.radial,?_,?_⟩
  · simp only [direction,jump]
    have hh := h.dir
    unfold direction at hh
    linarith only [hh]
  · intro p
    rw [jump_inside,jump_inside]
    exact h.inside p

theorem Aimed.turn (hx : 0 < q.a) (hy : q.b < 0) : Aimed q (Twelve.Three.turn q) := by
  refine ⟨?_,?_,?_,Twelve.Three.turn_inside q⟩
  · simp only [Square.far,Twelve.Three.turn,abs_neg,add_comm]
  · simp only [Twelve.Three.turn,neg_sq,add_comm]
  · simp only [direction,Twelve.Three.turn,ElevenOuter.beta]
    rw [show q.a / -q.b = (-q.b / q.a)⁻¹ by rw [inv_div],
      arctan_inv_of_pos (div_pos (neg_pos.mpr hy) hx),neg_div,arctan_neg]
    ring

theorem Aimed.orient (q : Square) (b : Bool)
    (hx : 0 < q.a) (hy : 0 < (Pressure.face q b).a) : Aimed q (Pressure.face q b) := by
  cases b
  · exact Aimed.refl q
  · exact Aimed.turn hx (neg_pos.mp hy)

theorem Aimed.positive (hx : 0 < o.a) : Aimed o (Track.positive o) := by
  unfold Track.positive
  split
  · exact Aimed.turn hx ‹_›
  · exact Aimed.refl _

theorem Aimed.fifth (hx : 0 < o.a) : Aimed o (Seam.fifth o) := by
  unfold Seam.fifth Seam.face
  split
  · simp only [neg_neg]
    exact Aimed.refl _
  · rename_i h
    let v : Square := ⟨o.b,-o.a,o.θ+π/2⟩
    have h₁ : Twelve.Three.turn v=o := by simp [Twelve.Three.turn,v]
    have h₂ := Aimed.turn (q:=v) (lt_of_not_ge h) (neg_lt_zero.mpr hx)
    rw [h₁] at h₂
    exact h₂.symm

theorem Link.transport (h : Link q t d) (a : Aimed q o) (b : Aimed t p) : Link o p d := by
  refine ⟨fun z x y => h.sep z ((a.inside z).mp x) ((b.inside z).mp y),?_⟩
  rw [a.dir,b.dir]
  exact h.ordered

theorem Link.reflect (h : Link q t d) : Link (mirror t) (mirror q) d := by
  refine ⟨sep_mirror (fun z x y => h.sep z y x),?_⟩
  rw [direction_mirror,direction_mirror]
  linarith only [h.ordered]

theorem Link.zero (h : ∀ z, q.inside z → ¬t.inside z) (d : direction q ≤ direction t) :
    Link q t 0 := by
  refine ⟨h,?_⟩
  simpa [tick] using d

theorem stepped (h : Band t q 6) (i j : Fin 6) (lt : i < j) :
    Link (h.site i) (h.site j) 38336 := by
  refine ⟨h.sep i j lt.ne,?_⟩
  have l := outer_gap_strong (h.norm i) (h.norm j) (h.outer i) (h.outer j)
    (h.sep i j lt.ne) (h.ordered lt.le)
  norm_num [tick,turnUnit]
  linarith only [l,pi_pos]

theorem reflected_bounds (h : InnerBounds q) : InnerBounds (mirror q) := by
  refine ⟨h.low,h.high,?_,?_,?_,?_⟩
  · simpa [mirror] using h.folded
  · simpa [mirror] using h.height
  · simpa [mirror,d2] using h.norm
  · simpa [mirror] using h.roof

end
end ElevenPilot.Clearing
