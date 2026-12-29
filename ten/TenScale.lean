module

public import TenFamily

@[expose] public section

/-!
# Ten squares of possibly unequal side lengths in a unit disk

The frame and center data have the same meaning as in Twelve.Square.
The side length is supplied separately. Radii are measured from the
origin in the original, unscaled world coordinates.
-/
namespace Twelve.TenClass
open Real Rigid TenMeasure
noncomputable section

def closedAt (q : Square) (d : ℝ) (z : Point) : Prop :=
  |(frame q.θ z).1-q.a| ≤ d/2 ∧ |(frame q.θ z).2-q.b| ≤ d/2

def insideAt (q : Square) (d : ℝ) (z : Point) : Prop :=
  |(frame q.θ z).1-q.a| < d/2 ∧ |(frame q.θ z).2-q.b| < d/2

def Mixed (Q : Fin 10 → Square) (d : Fin 10 → ℝ) : Prop :=
  (∀ i, 0 < d i) ∧ (∀ i z, closedAt (Q i) (d i) z → norm2 z ≤ 1) ∧
  ∀ i j, i ≠ j → ∀ z, insideAt (Q i) (d i) z → ¬insideAt (Q j) (d j) z

def optimum : ℝ := √2/3

theorem optimum_pos : 0 < optimum := by unfold optimum; positivity

def uniformScale (z : Point) : Point := (optimum*z.1,optimum*z.2)

def UniformFamily (Q : Fin 10 → Square) : Prop :=
  ∃ α : ℝ, ∃ p : Parameters, ∃ σ : Equiv.Perm (Fin 10),
    ∀ i, center (turn α (Q (σ i))) = uniformScale (p.sites i) ∧ aligned (turn α (Q (σ i)))

def normalized (q : Square) : Square := ⟨q.a/optimum,q.b/optimum,q.θ⟩

theorem scale_surjective : Function.Surjective uniformScale := by
  intro z
  exact ⟨(z.1/optimum,z.2/optimum),by simp only [uniformScale,mul_div_cancel₀ _ optimum_pos.ne']⟩

theorem scale_injective : Function.Injective uniformScale := by
  intro z z' he
  apply Prod.ext
  · exact mul_left_cancel₀ optimum_pos.ne' (congrArg Prod.fst he)
  · exact mul_left_cancel₀ optimum_pos.ne' (congrArg Prod.snd he)

theorem scale_norm (z : Point) : norm2 (uniformScale z) ≤ 1 ↔ norm2 z ≤ 9/2 := by
  have h : optimum^2 = 2/9 := by
    rw [optimum,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  simp only [uniformScale,norm2,mul_pow,h]
  constructor <;> intro e <;> linarith

private theorem scale_coordinates (q : Square) (z : Point) :
    |(frame q.θ (uniformScale z)).1-q.a| =
      optimum * |(frame (normalized q).θ z).1-(normalized q).a| ∧
    |(frame q.θ (uniformScale z)).2-q.b| =
      optimum * |(frame (normalized q).θ z).2-(normalized q).b| := by
  simp only [frame,uniformScale,normalized]
  have hp := optimum_pos
  have h (t : ℝ) : optimum * |t| = |optimum*t| := by rw [abs_mul,abs_of_pos hp]
  constructor <;> rw [h] <;> congr 1 <;> field_simp

theorem scale_closed (q : Square) (z : Point) :
    closedAt q optimum (uniformScale z) ↔ (normalized q).closed z := by
  rw [closedAt,(scale_coordinates q z).1,(scale_coordinates q z).2,Square.closed,
    show optimum/2 = optimum*(1/2) by ring,
    mul_le_mul_iff_right₀ optimum_pos,mul_le_mul_iff_right₀ optimum_pos]

theorem scale_inside (q : Square) (z : Point) :
    insideAt q optimum (uniformScale z) ↔ (normalized q).inside z := by
  rw [insideAt,(scale_coordinates q z).1,(scale_coordinates q z).2,Square.inside,
    show optimum/2 = optimum*(1/2) by ring,
    mul_lt_mul_iff_right₀ optimum_pos,mul_lt_mul_iff_right₀ optimum_pos]

theorem scale_center (q : Square) (α : ℝ) :
    uniformScale (center (turn α (normalized q))) = center (turn α q) := by
  have hp := optimum_pos.ne'
  ext <;> simp only [center,turn,frame,uniformScale,normalized] <;> field_simp

variable {Q : Fin 10 → Square} {d : Fin 10 → ℝ}

theorem mixed_scaled : Mixed Q (fun _ => optimum) ↔
    Packing (fun i => normalized (Q i)) (9/2) := by
  constructor
  · intro P
    refine ⟨fun i z hz => (scale_norm z).mp (P.2.1 i _ ((scale_closed _ _).mpr hz)),
        fun i j hij z hi hj => P.2.2 i j hij _
          ((scale_inside _ _).mpr hi) ((scale_inside _ _).mpr hj)⟩
  · intro P
    refine ⟨fun _ => optimum_pos,?_,?_⟩
    · intro i z
      obtain ⟨z,rfl⟩ := scale_surjective z
      exact fun hz => (scale_norm z).mpr (P.1 i _ ((scale_closed _ _).mp hz))
    · intro i j hij z
      obtain ⟨z,rfl⟩ := scale_surjective z
      exact fun hi hj => P.2 i j hij _ ((scale_inside _ _).mp hi) ((scale_inside _ _).mp hj)

theorem Mixed.shrink (P : Mixed Q d) (hd : ∀ i, optimum ≤ d i) :
    Mixed Q (fun _ => optimum) := by
  have h (i : Fin 10) : optimum/2 ≤ d i/2 := by linarith only [hd i]
  refine ⟨fun _ => optimum_pos,fun i z hz => P.2.1 i z
    ⟨hz.1.trans (h i),hz.2.trans (h i)⟩,?_⟩
  exact fun i j hij z hi hj => P.2.2 i j hij z
    ⟨hi.1.trans_le (h i),hi.2.trans_le (h i)⟩ ⟨hj.1.trans_le (h j),hj.2.trans_le (h j)⟩

theorem uniform_iff : UniformFamily Q ↔ InFamily (fun i => normalized (Q i)) := by
  constructor
  · rintro ⟨α,p,σ,h⟩
    refine ⟨α,p,σ,fun i => ⟨scale_injective ?_,(h i).2⟩⟩
    rw [scale_center,(h i).1]
  · rintro ⟨α,p,σ,h⟩
    refine ⟨α,p,σ,fun i => ⟨?_,(h i).2⟩⟩
    rw [← scale_center,(h i).1]

/-- Converse for arbitrary angle parameters, rotations and relabellings. -/
theorem InFamily.pack (H : InFamily Q) : Packing Q (9/2) := by
  obtain ⟨α,p,σ,h⟩ := H
  have hi (i : Fin 10) (z : Point) (hz : (Q (σ i)).inside z) :
      Ten.inside (p.sites i) 0 (frame α z) := by
    rw [← turned_inside α, aligned_inside (h i).2, (h i).1] at hz
    simpa [Ten.inside,Ten.frame] using hz
  constructor
  · intro i z hz
    obtain ⟨i,rfl⟩ := σ.surjective i
    rw [← turned_closed α, aligned_closed (h i).2, (h i).1] at hz
    rw [← norm_frame α,←Ten.facts.2.2.2]
    exact p.feasible.2.1 i _ (by simpa [Ten.closed,Ten.frame] using hz)
  · intro i j hij z hz hz'
    obtain ⟨i,rfl⟩ := σ.surjective i
    obtain ⟨j,rfl⟩ := σ.surjective j
    exact p.feasible.2.2 i j (fun e => hij (congrArg σ e)) _ (hi i z hz) (hi j z hz')

end
end Twelve.TenClass
