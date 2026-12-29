module
public import BadgeOpening
public import ElevenCycle
@[expose] public section

/-! ## The two six-square paths and their shared four-square interval

Reflection needs no strict ordering of centers tied at an angle.
For a path crossing the cut, reflect and then add a full turn to all
the lifted angles. This leaves both shared endpoints synchronized.
-/
namespace ElevenPilot
open Real Twelve StarterPanel
noncomputable section
set_option maxHeartbeats 1600000

variable {q t u : Square} {n : ℕ}

def Band.liftMirror (b : Band q (jump t 1) n) : Band (mirror t) (jump (mirror q) 1) n where
  site i := jump (b.reflect.site i) 1
  left := by simpa only [←mirror_shift t,jump_inner] using b.reflect.left
  right := b.reflect.right
  norm i := (b.reflect.norm _).jump _
  outer i := b.reflect.outer _
  far i := b.reflect.far _
  before i z := by
    rw [←mirror_shift t,jump_inside,jump_inside]
    exact b.reflect.before i z
  after i z := by
    rw [jump_inside,jump_inside]
    exact b.reflect.after i z
  sep i j ne z := by
    rw [jump_inside,jump_inside]
    exact b.reflect.sep i j ne z
  ordered := by
    intro i j hij
    dsimp only
    rw [jump_direction,jump_direction]
    exact add_le_add_left (b.reflect.ordered hij) _
  range i := by
    rw [←mirror_shift t,jump_direction,jump_direction,jump_direction]
    constructor
    · exact add_le_add_left (b.reflect.range i).1 _
    · exact add_le_add_left (b.reflect.range i).2 _
  lap := by
    rw [←mirror_shift t,jump_direction,jump_direction]
    linarith only [b.reflect.lap]

namespace Badge
open Pressure
variable {b c : Bool}

structure Ridge (q t u : Square) (b c : Bool) extends Preferred q t u b c where
  iq : InnerBounds q
  it : InnerBounds t
  iu : InnerBounds u
  qt : ∀ p, q.inside p → ¬t.inside p
  tu : ∀ p, t.inside p → ¬u.inside p
  qu : ∀ p, q.inside p → ¬u.inside p
  short : Band t u 2
  leftPath : Band t (jump q 1) 6
  rightPath : Band u (jump t 1) 6
  common₀ : leftPath.site 2 = rightPath.site 0
  common₁ : leftPath.site 3 = rightPath.site 1
  common₂ : leftPath.site 4 = rightPath.site 2
  common₃ : leftPath.site 5 = rightPath.site 3

variable {O : Fin 8 → Square} {s : ℝ}

def ridge (h : ThreeCore q t u O s 2 2 4) (hs : s ≤ R^2)
    (p : Preferred q t u b c) : Ridge q t u b c := by
  obtain ⟨hq,ht,hu⟩ := h.bounds hs
  exact ⟨p,hq,ht,hu,h.cycle.1.separated,h.cycle.2.1.separated,
    fun z a d => h.cycle.2.2.separated z d ((jump_inside _ _ _).mpr a),
    h.tuBand hs,h.tqBand hs,h.utBand hs,rfl,rfl,rfl,rfl⟩

def reflected (h : ThreeCore q t u O s 2 2 4) (hs : s ≤ R^2)
    (p : Preferred (mirror u) (mirror t) (mirror q) b c) :
    Ridge (mirror u) (mirror t) (mirror q) b c := by
  obtain ⟨hq,ht,hu⟩ := h.bounds hs
  exact ⟨p,Short.bounds_mirror hu,Short.bounds_mirror ht,Short.bounds_mirror hq,
    h.cycle.2.1.reverse.separated,h.cycle.1.reverse.separated,
    sep_mirror (fun z a d => h.cycle.2.2.separated z a ((jump_inside _ _ _).mpr d)),
    (h.qtBand hs).reflect,(h.utBand hs).liftMirror,(h.tqBand hs).liftMirror,rfl,rfl,rfl,rfl⟩

end Badge
end
end ElevenPilot
