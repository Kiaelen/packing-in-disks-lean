module
public import WideWalls
public import WideFlats
public import WideTilts
public import WideCheck

@[expose] public section
/-!
# Rigidity in the full 1/32 chart

Translations and sines of the orientation changes are measured in the
maximum norm. The nominal seventh height is the actual height and can be
any real number. Its frame is fixed to remove common rotation.
-/
namespace LocalEleven
open ElevenRoot SquareGrid Quadratic
noncomputable section
set_option maxHeartbeats 2400000

variable {t : Vec 26} {h r : ℝ} {ds : Moves}

theorem Attempt.shrink (z : Attempt t h ds) (g : Within ds) : size ds ≤ 1/10000 := by
  apply LocalEleven.reduce _ (vec_bound g)
  intro i
  fin_cases i
  · exact wideRow0 z
  · exact wideRow1 z
  · exact wideRow2 z
  · exact wideRow3 z
  · exact wideRow4 z
  · exact wideRow5 z
  · exact wideRow6 z
  · exact wideRow7 z
  · exact wideRow8 z
  · exact wideRow9 z
  · exact wideRow10 z
  · exact wideRow11 z
  · exact wideRow12 z
  · exact wideRow13 z
  · exact wideRow14 z
  · exact wideRow15 z
  · exact wideRow16 z
  · exact wideRow17 z
  · exact wideRow18 z
  · exact wideRow19 z
  · exact wideRow20 z
  · exact wideRow21 z
  · exact wideRow22 z
  · exact wideRow23 z
  · exact wideRow24 z
  · exact wideRow25 z
  · exact wideRow26 z
  · exact wideRow27 z
  · exact wideRow28 z
  · exact wideRow29 z
  · exact wideRow30 z
  · exact wideRow31 z
  · exact wideRow32 z

theorem rigidity (he : Enclosed t) (hc : Contacts t) (g : Within ds)
    (hr : r ≤ t 25) (hp : Packing (moved t h ds) 1 r) :
    (∀ i, ds i = idle) ∧ r = t 25 ∧ bottom t ≤ h ∧ h ≤ top t := by
  have hh := g.force he (by linarith only [hr,radius_bounds he]) hp
  have ha : Attempt t h ds := ⟨he,hc,hh,g.axis,bounded g,expand hp hr⟩
  exact no_motion he hc hh g.valid g.height g.axis (ha.shrink g) hr hp

theorem optimum (he : Enclosed t) (hc : Contacts t) (g : Within ds)
    (hp : Packing (moved t h ds) 1 r) : t 25 ≤ r := by
  by_contra! hl
  exact hl.ne (rigidity he hc g hl.le hp).2.1

theorem family_iff (he : Enclosed t) (hc : Contacts t) (g : Within ds) :
    Packing (moved t h ds) 1 (t 25) ↔ (∀ i, ds i = idle) ∧ bottom t ≤ h ∧ h ≤ top t := by
  refine ⟨fun hp => ?_,fun ⟨hd,hm⟩ => ?_⟩
  · obtain ⟨h1,_,h2⟩ := rigidity he hc g le_rfl hp
    exact ⟨h1,h2⟩
  · have hf : moved t h ds = layout t h := by
      funext i
      simp [moved,hd,idle,Motion.act,layout]
    rw [hf]
    exact (slider_iff he hc).mpr hm

theorem local_result :
    ∃ t : Vec 26, Enclosed t ∧ Contacts t ∧
      2.213866846133286448840042886874505350034675067281832371153615 < t 25 ∧
      t 25 < 2.213866846133286448840042886874505350034675067281832371153616 ∧
      bottom t < top t ∧
      (∀ h, Packing (layout t h) 1 (t 25) ↔ bottom t ≤ h ∧ h ≤ top t) ∧
      (∀ ds : Moves, Within ds → ∀ h r, r ≤ t 25 → Packing (moved t h ds) 1 r →
        (∀ i, ds i = idle) ∧ r = t 25 ∧ bottom t ≤ h ∧ h ≤ top t) := by
  obtain ⟨t,⟨he,hc⟩,_⟩ := contacts_unique
  exact ⟨t,he,hc,(radius_bounds he).1,(radius_bounds he).2,moving_nontrivial he,
    fun h => slider_iff he hc,fun _ g _ _ hr hp => rigidity he hc g hr hp⟩

end
end LocalEleven
