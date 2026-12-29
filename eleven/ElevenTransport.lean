module
public import ElevenOrbit
public import DiskTwelveCore
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section
/-! ## Passing between a real angle and a unit vector, including the boundary -/
namespace ElevenRoot
open Real SquareGrid Filter Topology
noncomputable section
set_option maxHeartbeats 1800000

def asPose (q : Twelve.Square) : Pose := ⟨cos q.θ,sin q.θ,q.a,q.b⟩

theorem valid_asPose (q : Twelve.Square) : valid (asPose q) := cos_sq_add_sin_sq _

theorem asPose_inside (q : Twelve.Square) (z : Point) :
    inside (asPose q) 1 z ↔ q.inside z := by
  simp only [asPose,inside,X,Y,Twelve.Square.inside,Twelve.frame,mul_comm]

theorem asPose_closed (q : Twelve.Square) (z : Point) :
    closed (asPose q) 1 z ↔ q.closed z := by
  simp only [asPose,closed,X,Y,Twelve.Square.closed,Twelve.frame,mul_comm]

theorem asPose_onto (p : Pose) (h : valid p) : ∃ q, asPose q = p := by
  unfold valid at h
  have h1 : cos (arccos p.u) = p.u := cos_arccos (by nlinarith [sq_nonneg p.v])
    (by nlinarith [sq_nonneg p.v])
  have h2 : sin (arccos p.u) = |p.v| := by
    rw [sin_arccos,show 1-p.u^2=p.v^2 by linarith,Real.sqrt_sq_eq_abs]
  rcases le_total 0 p.v with g|g
  · refine ⟨⟨p.a,p.b,arccos p.u⟩,?_⟩
    simp only [asPose,h1,h2,abs_of_nonneg g]
  · refine ⟨⟨p.a,p.b,-arccos p.u⟩,?_⟩
    simp only [asPose,cos_neg,sin_neg,h1,h2,abs_of_nonpos g,neg_neg]

theorem asPose_packed {n : ℕ} (Q : Fin n → Twelve.Square) (r : ℝ) :
    Packing (asPose ∘ Q) 1 r ↔ 0 ≤ r ∧ Twelve.Packing Q (r^2) := by
  simp only [Packing,Twelve.Packing,apart,Function.comp_apply,asPose_inside,asPose_closed,
    valid_asPose,implies_true,true_and,Twelve.norm2]

theorem place_eq (α : ℝ) (b : Bool) (z : Point) :
    place α b z = flipPoint b (Twelve.frame (-α) z) := by
  unfold place Twelve.frame
  simp only [sin_neg,cos_neg]
  congr 1
  apply Prod.ext <;> dsimp <;> ring

theorem place_norm (α : ℝ) (b : Bool) (z : Point) :
    Twelve.norm2 (place α b z) = Twelve.norm2 z := by
  rw [place_eq,←Twelve.norm_frame (-α) z]
  cases b <;> simp [flipPoint,Twelve.norm2]

theorem place_onto (α : ℝ) (b : Bool) : Function.Surjective (place α b) := by
  intro z
  refine ⟨Twelve.frame α (flipPoint b z),?_⟩
  rw [place_eq]
  have h := Twelve.frame_inv (-α) (flipPoint b z)
  rw [neg_neg] at h
  rw [h]
  cases b <;> simp [flipPoint]

theorem extend_wall {p : Pose} {r : ℝ} (hp : valid p)
    (h : ∀ z, inside p 1 z → Twelve.norm2 z ≤ r^2) :
    ∀ z, closed p 1 z → z.1^2+z.2^2 ≤ r^2 := by
  intro z hz
  let w (t : ℝ) := world p (p.a+(1-t)*(X p z-p.a)) (p.b+(1-t)*(Y p z-p.b))
  have h0 : w 0 = z := by
    simpa [w] using world_frame hp z
  have hw (t : ℝ) (ht : 0 < t) (ht' : t < 1) : inside p 1 (w t) := by
    unfold inside w
    rw [(frame_world hp _ _).1,(frame_world hp _ _).2]
    exact ⟨Twelve.Rigid.shrink_coordinate _ _ _ hz.1 ht ht',
      Twelve.Rigid.shrink_coordinate _ _ _ hz.2 ht ht'⟩
  by_contra! e
  have hb : ∀ᶠ t in 𝓝 (0:ℝ), r^2 < Twelve.norm2 (w t) := by
    apply ContinuousAt.eventually_lt continuousAt_const
    · simp only [w,world,Twelve.norm2]; fun_prop
    · rw [h0]; exact e
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,ht',hgt⟩ := (hpos.and (((eventually_lt_nhds zero_lt_one).and
    hb).filter_mono nhdsWithin_le_nhds)).exists
  exact not_lt.mpr (h _ (hw t ht ht')) hgt

theorem Congruent.pack {f g : Fin 11 → Pose} {r : ℝ} (e : Congruent f g)
    (hf : ∀ i, valid (f i)) (h : Packing g 1 r) : Packing f 1 r := by
  obtain ⟨a,b,σ,hσ⟩ := e
  refine ⟨h.1,hf,?_,?_⟩
  · intro i
    obtain ⟨j,rfl⟩ := σ.surjective i
    apply extend_wall (hf _)
    intro z hz
    obtain ⟨w,rfl⟩ := place_onto a b z
    have hi := (hσ j w).mp hz
    rw [place_norm]
    exact h.2.2.1 j w ⟨hi.1.le,hi.2.le⟩
  · intro i j hij z hi hj
    obtain ⟨k,rfl⟩ := σ.surjective i
    obtain ⟨l,rfl⟩ := σ.surjective j
    obtain ⟨w,rfl⟩ := place_onto a b z
    exact h.2.2.2 k l (fun e => hij (congrArg σ e)) w ((hσ _ _).mp hi) ((hσ _ _).mp hj)

theorem Congruent.pull {f g : Fin 11 → Pose} {r : ℝ} (e : Congruent f g)
    (hg : ∀ i, valid (g i)) (h : Packing f 1 r) : Packing g 1 r := by
  obtain ⟨a,b,σ,hσ⟩ := e
  refine ⟨h.1,hg,?_,?_⟩
  · intro i
    apply extend_wall (hg _)
    intro z hz
    have hi := (hσ i z).mpr hz
    rw [←place_norm a b z]
    exact h.2.2.1 (σ i) _ ⟨hi.1.le,hi.2.le⟩
  · intro i j hij z hi hj
    exact h.2.2.2 _ _ (σ.injective.ne hij) _ ((hσ _ _).mpr hi) ((hσ _ _).mpr hj)

end
end ElevenRoot
