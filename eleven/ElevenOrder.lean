module
public import ElevenTransport
public import TraceEleven

@[expose] public section
/-!
# Recovering a permutation of the original labels

The construction uses a single list of outer witnesses. In particular
the outer witnesses in the three separate gaps are not used as if they
belonged to the same realization.
-/
namespace ElevenPilot
open Twelve Real ElevenRoot
noncomputable section
set_option maxHeartbeats 1600000

variable {q t u : Square} {Q : Fin 11 → Square} {O : Fin 8 → Square} {s : ℝ} {a b c : ℕ}

/-- List with three inner squares followed by the outer squares in cyclic order. -/
def traceList (q t u : Square) (O : Fin 8 → Square) : Fin 11 → Square :=
  Fin.cons q (Fin.cons t (Fin.cons u O))

private def Separate {n : ℕ} (F : Fin n → Square) : Prop :=
  ∀ i j, i ≠ j → ∀ z, (F i).inside z → ¬(F j).inside z

private theorem prepend {n : ℕ} {F : Fin n → Square} {y : Square}
    (hh : ∀ i z, y.inside z → ¬(F i).inside z) (hf : Separate F) :
    Separate (Fin.cons y F) := by
  intro i j hij
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [Fin.cons_succ,Fin.cons_zero]
  · exact (hij rfl).elim
  · exact hh _
  · exact fun z hi hj => hh _ z hj hi
  · exact hf _ _ (fun e => hij (congrArg Fin.succ e))

private theorem ts {n : ℕ} {F : Fin n → Square} {x y : Square}
    (hx : ∀ z, x.inside z → ¬y.inside z)
    (hy : ∀ i z, x.inside z → ¬(F i).inside z) :
    ∀ i z, x.inside z → ¬((Fin.cons y F : Fin (n+1) → Square) i).inside z := by
  intro i
  cases i using Fin.cases
  · exact hx
  · rw [Fin.cons_succ]; exact hy _

private theorem is_separate (h : ThreeCore q t u O s a b c) :
    Separate (traceList q t u O) := by
  have hqu : ∀ z, q.inside z → ¬u.inside z := fun z hq hu =>
    h.cycle.2.2.separated z hu ((jump_inside _ _ _).mpr hq)
  exact prepend (ts h.cycle.1.separated (ts hqu h.qo))
    (prepend (ts h.cycle.2.1.separated h.toOuter) (prepend h.uo h.sep))

private theorem listed {n : ℕ} {F : Fin n → Square} {y : Square}
    (hy : Chosen Q y) (h : ∀ i, Chosen Q (F i)) :
    ∀ i, Chosen Q ((Fin.cons y F : Fin (n+1) → Square) i) := by
  intro i
  cases i using Fin.cases
  · exact hy
  · rw [Fin.cons_succ]; exact h _

/-- Numbering used in the contact equations. Reflection interchanges
the inner squares at the ends of the two-outer gap. -/
def seat (flip : Bool) : Fin 11 → Fin 11 :=
  if flip then ![10,0,9,6,8,4,1,2,3,5,7] else ![5,1,6,9,7,3,0,2,4,10,8]

private theorem seat_injective (flip : Bool) : Function.Injective (seat flip) := by
  change ∀ i j : Fin 11, seat flip i = seat flip j → i = j
  cases flip <;> decide +kernel

def viewSquare (flip : Bool) (y : Square) := if flip then mirror y else y

def seated (flip : Bool) (q t u : Square) (O : Fin 8 → Square) (i : Fin 11) :=
  viewSquare flip (traceList q t u O (seat flip i))

theorem viewed_inside (flip : Bool) (y : Square) (z : Point) :
    (viewSquare flip y).inside z ↔ y.inside (flipPoint flip z) := by
  cases flip
  · rfl
  · exact mirror_inside y z

theorem seating (h : ThreeCore q t u O s a b c) (ho : Source Q q t u O) (flip : Bool) :
    ∃ σ : Equiv.Perm (Fin 11), ∀ i z, (seated flip q t u O i).inside z ↔
        (Q (σ i)).inside (flipPoint flip z) := by
  obtain ⟨hq,ht,hu,hO⟩ := ho
  have hi : ∀ i, Chosen Q (traceList q t u O i) := listed hq (listed ht (listed hu hO))
  unfold Chosen at hi
  choose f hf using hi
  have inj : Function.Injective f := by
    intro i j he
    by_contra hij
    have hz := Rigid.inside_center (traceList q t u O i)
    have hy := (hf i _).mp hz
    rw [he] at hy
    exact is_separate h i j hij _ hz ((hf j _).mpr hy)
  have hb := Finite.injective_iff_bijective.mp (inj.comp (seat_injective flip))
  refine ⟨Equiv.ofBijective _ hb,fun i z => ?_⟩
  exact (viewed_inside _ _ _).trans (hf _ _)

end
end ElevenPilot
