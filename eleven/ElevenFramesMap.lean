module
public import ElevenOrder

@[expose] public section
/-! ## Choosing axes for the local chart -/
namespace ElevenPilot
open Twelve Real ElevenRoot
noncomputable section
set_option maxHeartbeats 1600000

def orient (p : Tile) : ℕ → Tile
  | 0 => p
  | n+1 => let r := orient p n; ⟨r.x,r.y,-r.v,r.u⟩

theorem orient_unit (p : Tile) (h : p.Unit) (n : ℕ) : (orient p n).Unit := by
  induction n with
  | zero => exact h
  | succ n ih => simpa only [Tile.Unit,orient,neg_sq,add_comm] using ih

theorem orient_inside (p : Tile) (n : ℕ) (z : Point) :
    SquareGrid.inside (orient p n).pose 1 z ↔ SquareGrid.inside p.pose 1 z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [←ih,orient]
    generalize orient p n = r
    simp only [SquareGrid.inside,SquareGrid.X,SquareGrid.Y,Tile.pose]
    rw [show -r.v*z.1+r.u*z.2-(-r.v*r.x+r.u*r.y) =
      r.u*z.2-r.v*z.1-(r.u*r.y-r.v*r.x) by ring,
      show -r.v*z.2-r.u*z.1-(-r.v*r.y-r.u*r.x) =
      -(r.u*z.1+r.v*z.2-(r.u*r.x+r.v*r.y)) by ring,abs_neg,and_comm]

/-- Before the permitted quarter turns. -/
def anchorTile (q : Square) (α : ℝ) : Tile :=
  let u := cos (q.θ-α)
  let v := sin (q.θ-α)
  ⟨u*q.a-v*q.b, v*q.a+u*q.b,u,v⟩

theorem anchor_inside (q : Square) (α : ℝ) (z : Point) :
    SquareGrid.inside (anchorTile q α).pose 1 z ↔ q.inside (frame (-α) z) := by
  have he : (anchorTile q α).pose = asPose (Rigid.turn α q) := by
    simp only [anchorTile,Tile.pose,asPose,Rigid.turn]
    congr 1
    · linear_combination q.a * cos_sq_add_sin_sq (q.θ-α)
    · linear_combination q.b * cos_sq_add_sin_sq (q.θ-α)
  rw [he,asPose_inside,←Rigid.turned_inside α q,frame_inv]

def quartersAt : Fin 11 → ℕ := ![0,1,0,2,3,1,2,3,1,2,2]

def fromSeats (S : Fin 11 → Square) (i : Fin 11) :=
  orient (anchorTile (S i) ((S 6).θ-π)) (quartersAt i)

def realized (flip : Bool) (q t u : Square) (O : Fin 8 → Square) :=
  fromSeats (seated flip q t u O)

theorem fromSeats_unit (S : Fin 11 → Square) (i : Fin 11) : (fromSeats S i).Unit :=
  orient_unit (anchorTile (S i) ((S 6).θ-π)) (cos_sq_add_sin_sq _) _

theorem slider_fixed (S : Fin 11 → Square) :
    fromSeats S 6 = ⟨-(S 6).a,-(S 6).b,1,0⟩ := by
  change orient (anchorTile (S 6) _) 2 = _
  simp [anchorTile,orient]

variable {q t u : Square} {Q : Fin 11 → Square} {O : Fin 8 → Square} {s : ℝ} {a b c : ℕ}

theorem recovered (h : ThreeCore q t u O s a b c) (ho : Source Q q t u O) (flip : Bool) :
    Congruent (asPose ∘ Q) (Tile.pose ∘ realized flip q t u O) := by
  obtain ⟨σ,hσ⟩ := seating h ho flip
  let α := (seated flip q t u O 6).θ-π
  refine ⟨α,flip,σ,fun i z => ?_⟩
  simp only [Function.comp_apply,asPose_inside,place_eq,realized,fromSeats,orient_inside,anchor_inside]
  exact (hσ i (frame (-α) z)).symm

end
end ElevenPilot
