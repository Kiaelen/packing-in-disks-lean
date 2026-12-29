module
public import ElevenMixScale
@[expose] public section

/-!
# No individual side can be enlarged

For a nonnegative excess side length, shift the corresponding unit square
horizontally by at most half the excess. This is legal in every choice of
frame, even when the two unit-square descriptions agree only as open sets.
The local theorem leaves one vertical freedom but no horizontal one.
-/
namespace ElevenRoot
open SquareGrid Quadratic LocalEleven
noncomputable section
set_option maxHeartbeats 1200000

private theorem push_open {p : Pose} {s x : ℝ} {w z : Point}
    (hp : valid p) (hx : 0 ≤ x) (hs : x ≤ (s-1)/2) (hw : Twelve.norm2 w = x^2)
    (hz : inside p 1 (z.1-w.1,z.2-w.2)) : inside p s z := by
  have eq : X p w ^ 2 + Y p w ^ 2 = x^2 := (norm_frame hp w).trans hw
  have bound (a b : ℝ) (hab : a^2+b^2 = x^2) : |a| ≤ x :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg b],by nlinarith [sq_nonneg b]⟩
  have bx := bound _ _ eq
  have by' := bound (Y p w) (X p w) (by rw [add_comm,eq])
  rw [inside,show X p (z.1-w.1,z.2-w.2) = X p z-X p w by simp only [X]; ring,
    show Y p (z.1-w.1,z.2-w.2) = Y p z-Y p w by simp only [Y]; ring] at hz
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hz.1
  obtain ⟨h₃,h₄⟩ := abs_lt.mp hz.2
  constructor
  · exact abs_lt.mpr ⟨by linarith [(abs_le.mp bx).1],by linarith [(abs_le.mp bx).2]⟩
  · exact abs_lt.mpr ⟨by linarith [(abs_le.mp by').1],by linarith [(abs_le.mp by').2]⟩

private theorem shift_point (α : ℝ) (b : Bool) (z : Point) (x : ℝ) :
    place α b (z.1-x,z.2) =
      ((place α b z).1-(place α b (x,0)).1,(place α b z).2-(place α b (x,0)).2) := by
  cases b <;> simp [place,flipPoint] <;> constructor <;> ring

private theorem shift_inside (p : Tile) (x : ℝ) (z : Point) :
    inside ((Motion.mk x 0 1 0).act p).pose 1 z →
    inside p.pose 1 (z.1-x,z.2) := by
  simp only [Motion.act,Tile.pose,inside,X,Y,one_mul,zero_mul,add_zero,sub_zero]
  rw [show p.u*(z.1-x)+p.v*z.2-(p.u*p.x+p.v*p.y) =
      p.u*z.1+p.v*z.2-(p.u*(p.x+x)+p.v*p.y) by ring,
    show p.u*z.2-p.v*(z.1-x)-(p.u*p.y-p.v*p.x) =
      p.u*z.2-p.v*z.1-(p.u*p.y-p.v*(p.x+x)) by ring]
  exact id

variable {t : Vec 26} {f : Fin 11 → Pose} {d : Fin 11 → ℝ}

/-- The unit minimum in a classified arrangement forces all lengths to be one. -/
theorem InFamily.no_enlargement (he : Enclosed t) (hc : Contacts t)
    (hf : InFamily t f) (P : Varied f d (t 25)) (hd : ∀ i, 1 ≤ d i) :
    ∀ i, d i = 1 := by
  obtain ⟨_,h,_,_,α,b,σ,hs⟩ := hf
  let x (i : Fin 11) := min ((d (σ i)-1)/2) (1/32)
  let D : Moves := fun i => ⟨x i,0,1,0⟩
  have hx (i) : 0 ≤ x i := le_min (by linarith only [hd (σ i)]) (by norm_num)
  have hw : Within D := by
    refine ⟨fun i => ?_,fun i => ?_,fun i => ?_,fun i => ?_,rfl,rfl⟩
    · norm_num [D,Motion.Valid]
    · change |x i| ≤ 1/32
      rw [abs_of_nonneg (hx i)]
      exact min_le_right _ _
    · norm_num [D]
    · norm_num [D]
  have hv (i) : valid (moved t h D i) := (hw.valid i).act (units hc h i)
  have hi (i) (z : Point) (hz : inside (moved t h D i) 1 z) :
      inside (f (σ i)) (d (σ i)) (place α b z) := by
    have hz' := (hs i _).mpr (shift_inside (board t h i) (x i) z hz)
    rw [shift_point] at hz'
    refine push_open (P.2.2.1 _) (hx i) (min_le_left _ _) ?_ hz'
    rw [place_norm]
    simp [Twelve.norm2]
  have pack : Packing (moved t h D) 1 (t 25) := by
    refine ⟨P.1,hv,?_,?_⟩
    · intro i
      apply extend_wall (hv i)
      intro z hz
      rw [← place_norm α b]
      have hb := hi i z hz
      exact P.2.2.2.1 (σ i) _ ⟨hb.1.le,hb.2.le⟩
    · exact fun i j hij z h₁ h₂ =>
        P.2.2.2.2 _ _ (σ.injective.ne hij) _ (hi i z h₁) (hi j z h₂)
  intro k
  obtain ⟨i,rfl⟩ := σ.surjective k
  have hzero : x i = 0 := congrArg Motion.dx ((rigidity he hc hw le_rfl pack).1 i)
  apply le_antisymm _ (hd _)
  by_contra! hgt
  have hpos : 0 < x i := lt_min (by linarith only [hgt]) (by norm_num)
  exact hpos.ne' hzero

end
end ElevenRoot
