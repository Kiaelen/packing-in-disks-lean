module
public import ElevenCapacity
@[expose] public section

/-! ## From a complete chart classification to threshold results -/
namespace ElevenRoot
open Real SquareGrid Quadratic
noncomputable section
set_option maxHeartbeats 2000000

def Complete : Prop := ∀ ⦃t : Vec 26⦄, Enclosed t → Contacts t →
  IsLeast {r : ℝ | UnitFeasible 11 r} (t 25) ∧
    ∀ f : Fin 11 → Pose, Packing f 1 (t 25) ↔ InFamily t f

theorem Complete.identify (h : Complete) {t : Vec 26} (he : Enclosed t) (hc : Contacts t) :
    radius 11 = t 25 := by
  have a := (h he hc).1
  exact a.isGLB.sInf_eq

theorem twelve_up {r : ℝ} (hr : √5 ≤ r) : UnitFeasible 12 r := by
  obtain ⟨Q,hQ⟩ := Twelve.least_squared.1
  have hs : 0 ≤ r := (sqrt_nonneg _).trans hr
  refine ⟨asPose ∘ Q,(asPose_packed Q r).mpr ⟨hs,?_⟩⟩
  have hb : 5 ≤ r^2 := by
    have a := pow_le_pow_left₀ (sqrt_nonneg _) hr 2
    rwa [sq_sqrt (by norm_num : (0:ℝ) ≤ 5)] at a
  exact ⟨fun i z hz => (hQ.1 i z hz).trans hb,hQ.2⟩

theorem Complete.threshold (h : Complete) :
    IsLeast {r : ℝ | UnitFeasible 11 r} (radius 11) ∧
    2.213866846133286448840042886874505350034675067281832371153615 < radius 11 ∧
    radius 11 < 2.213866846133286448840042886874505350034675067281832371153616 := by
  obtain ⟨t,⟨he,hc⟩,_⟩ := contacts_unique
  rw [h.identify he hc]
  exact ⟨(h he hc).1,radius_bounds he⟩

theorem Complete.whole (h : Complete) (r : ℝ) :
    IsGreatest {n : ℕ | UnitFeasible n r} 11 ↔ radius 11 ≤ r ∧ r < √5 := by
  constructor
  · intro a
    refine ⟨h.threshold.1.2 a.1,?_⟩
    by_contra! hl
    exact (by decide : ¬(12:ℕ) ≤ 11) (a.2 (twelve_up hl))
  obtain ⟨t,⟨he,hc⟩,_⟩ := contacts_unique
  rw [h.identify he hc]
  exact fun h => eleven_capacity he hc h.1 h.2

theorem Complete.exactly (h : Complete) (r : ℝ) :
    IsLeast {s : ℝ | UnitFeasible 11 s} r ↔
    ∃ t : Vec 26, Enclosed t ∧ Contacts t ∧ t 25=r := by
  constructor
  · intro a
    obtain ⟨t,⟨he,hc⟩,_⟩ := contacts_unique
    exact ⟨t,he,hc,(h he hc).1.unique a⟩
  rintro ⟨t,he,hc,rfl⟩
  exact (h he hc).1

theorem Complete.membership (h : Complete) (f : Fin 11 → Pose) :
    Packing f 1 (radius 11) ↔ ∃ t : Vec 26, Enclosed t ∧ Contacts t ∧ InFamily t f := by
  constructor
  · obtain ⟨t,⟨he,hc⟩,_⟩ := contacts_unique
    rw [h.identify he hc]
    exact fun a => ⟨t,he,hc,((h he hc).2 f).mp a⟩
  rintro ⟨t,he,hc,a⟩
  rw [h.identify he hc]
  exact ((h he hc).2 f).mpr a

end
end ElevenRoot
