module
public import ElevenGlobal
public import ElevenMixed
public import ElevenDistinct
public import ElevenStable
public import AffineCover

@[expose] public section
namespace ElevenDisk
open Real SquareGrid Quadratic ElevenRoot
noncomputable section

/-- The indicated box isolates exactly one solution of the contact equations. -/
theorem isolated : ∃! t : Vec 26, Enclosed t ∧ Contacts t :=
  contacts_unique

/-- The minimum is attained. The two strict bounds differ by 10⁻⁶⁰. -/
theorem minimum :
    IsLeast {r : ℝ | UnitFeasible 11 r} (radius 11) ∧
    2.213866846133286448840042886874505350034675067281832371153615 < radius 11 ∧
    radius 11 < 2.213866846133286448840042886874505350034675067281832371153616 :=
  ElevenPilot.global_result.threshold

/-- An exact specification by polynomial equalities and a rational box. -/
theorem exact_radius (r : ℝ) :
    IsLeast {s : ℝ | UnitFeasible 11 s} r ↔
      ∃ t : Vec 26, Enclosed t ∧ Contacts t ∧ t 25 = r :=
  ElevenPilot.global_result.exactly r

/-- Complete classification with arbitrary frames and labels. -/
theorem classification (f : Fin 11 → Pose) :
    Packing f 1 (radius 11) ↔ ∃ t : Vec 26, Enclosed t ∧ Contacts t ∧ InFamily t f :=
  ElevenPilot.global_result.membership f

/-- Both endpoints are attained. The height of site seven ranges over
a nondegenerate closed interval when the other ten sites are fixed. -/
theorem slider (t : Vec 26) (he : Enclosed t) (hc : Contacts t) :
    bottom t < top t ∧
    ∀ h : ℝ, Packing (layout t h) 1 (radius 11) ↔ bottom t ≤ h ∧ h ≤ top t := by
  rw [ElevenPilot.global_result.identify he hc]
  exact ⟨moving_nontrivial he,fun _ => slider_iff he hc⟩

/-- The free parameter labels inequivalent packing orbits. -/
theorem distinct (t : Vec 26) (he : Enclosed t) (hc : Contacts t) (h k : ℝ)
    (hh : Moving t h) (hk : Moving t k)
    (hs : Congruent (layout t h) (layout t k)) : h = k :=
  distinct_heights he hc hh hk hs

/-- Uniform stability on a specified closed interval of disk radii. -/
theorem stability (f : Fin 11 → Pose) (r : ℝ) (hp : Packing f 1 r)
    (hr : radius 11 ≤ r) (hu : r ≤ 2.21386685) :
    ∃ t : Vec 26, Enclosed t ∧ Contacts t ∧ t 25 = radius 11 ∧ CloseTo t r f := by
  obtain ⟨t,⟨he,hc⟩,_⟩ := contacts_unique
  rw [ElevenPilot.global_result.identify he hc] at hr ⊢
  exact ⟨t,he,hc,rfl,ElevenPilot.stability ElevenPilot.three_inner_bound
    ElevenPilot.all224 ElevenPilot.Clearing.all233 LocalEleven.Affine.signs he hc hr hu hp⟩

/-- The full half-open range on which exactly eleven unit squares fit. -/
theorem capacity (r : ℝ) :
    IsGreatest {n : ℕ | UnitFeasible n r} 11 ↔ radius 11 ≤ r ∧ r < √5 :=
  ElevenPilot.global_result.whole r

/-- The largest possible minimum side when lengths vary independently. -/
theorem largest_minimum :
    IsGreatest {s : ℝ | ∃ f d, Varied f d 1 ∧ s = ⨅ i, d i} (1/radius 11) := by
  obtain ⟨t,⟨he,hc⟩,_⟩ := contacts_unique
  rw [ElevenPilot.global_result.identify he hc]
  exact varied_capacity he (ElevenPilot.global_result he hc).1

/-- Even the movable square cannot be enlarged at equality. -/
theorem equality (f : Fin 11 → Pose) (d : Fin 11 → ℝ) :
    (Varied f d 1 ∧ (⨅ i, d i) = 1/radius 11) ↔
      (∀ i, d i = 1/radius 11) ∧
      ∃ t : Vec 26, Enclosed t ∧ Contacts t ∧ InFamily t (dilate (radius 11) ∘ f) := by
  obtain ⟨t,⟨he,hc⟩,hu⟩ := contacts_unique
  rw [ElevenPilot.global_result.identify he hc,
    varied_extremal he hc (ElevenPilot.global_result he hc).2 f d]
  refine and_congr_right fun _ => ⟨fun h => ⟨t,he,hc,h⟩,?_⟩
  rintro ⟨u,heu,hcu,h⟩
  have e := hu u ⟨heu,hcu⟩
  subst u
  exact h

end
end ElevenDisk
