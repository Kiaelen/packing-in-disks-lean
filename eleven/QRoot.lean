module
public import QCheck
public import QIdent

@[expose] public section
namespace ElevenRoot
open Quadratic
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

theorem identities (x : Vec 26) : val equations x = 0 ↔ Contacts (position x) := by
  constructor
  · intro h
    exact ⟨(identity0 x).mp (congrFun h 0),
      (identity1 x).mp (congrFun h 1),
      (identity2 x).mp (congrFun h 2),
      (identity3 x).mp (congrFun h 3),
      (identity4 x).mp (congrFun h 4),
      (identity5 x).mp (congrFun h 5),
      (identity6 x).mp (congrFun h 6),
      (identity7 x).mp (congrFun h 7),
      (identity8 x).mp (congrFun h 8),
      (identity9 x).mp (congrFun h 9),
      (identity10 x).mp (congrFun h 10),
      (identity11 x).mp (congrFun h 11),
      (identity12 x).mp (congrFun h 12),
      (identity13 x).mp (congrFun h 13),
      (identity14 x).mp (congrFun h 14),
      (identity15 x).mp (congrFun h 15),
      (identity16 x).mp (congrFun h 16),
      (identity17 x).mp (congrFun h 17),
      (identity18 x).mp (congrFun h 18),
      (identity19 x).mp (congrFun h 19),
      (identity20 x).mp (congrFun h 20),
      (identity21 x).mp (congrFun h 21),
      (identity22 x).mp (congrFun h 22),
      (identity23 x).mp (congrFun h 23),
      (identity24 x).mp (congrFun h 24),
      (identity25 x).mp (congrFun h 25)⟩
  · intro h
    funext i
    fin_cases i
    · exact (identity0 x).mpr h.wall1
    · exact (identity1 x).mpr h.wall2
    · exact (identity2 x).mpr h.wall3
    · exact (identity3 x).mpr h.wall4
    · exact (identity4 x).mpr h.wall5
    · exact (identity5 x).mpr h.wall6
    · exact (identity6 x).mpr h.wall7
    · exact (identity7 x).mpr h.wall8
    · exact (identity8 x).mpr h.wall9
    · exact (identity9 x).mpr h.wall10
    · exact (identity10 x).mpr h.parallel1
    · exact (identity11 x).mpr h.parallel2
    · exact (identity12 x).mpr h.parallel3
    · exact (identity13 x).mpr h.parallel4
    · exact (identity14 x).mpr h.parallel5
    · exact (identity15 x).mpr h.parallel6
    · exact (identity16 x).mpr h.parallel7
    · exact (identity17 x).mpr h.parallel8
    · exact (identity18 x).mpr h.parallel9
    · exact (identity19 x).mpr h.tilted1
    · exact (identity20 x).mpr h.tilted2
    · exact (identity21 x).mpr h.tilted3
    · exact (identity22 x).mpr h.tilted4
    · exact (identity23 x).mpr h.tilted5
    · exact (identity24 x).mpr h.unitA
    · exact (identity25 x).mpr h.unitB

theorem contacts_unique : ∃! t, Enclosed t ∧ Contacts t := by
  obtain ⟨x,⟨hx,he⟩,hu⟩ := solution
  refine ⟨position x,⟨in_box hx,(identities x).mp he⟩,?_⟩
  rintro t ⟨ht,hc⟩
  let y : Vec 26 := fun i => scale*t i-seed i
  have hy : y ∈ cube 26 := by
    apply Metric.mem_closedBall.mpr
    exact (dist_pi_le_iff zero_le_one).mpr (fun i => by
      rw [Real.dist_eq,Pi.zero_apply,sub_zero]; exact ht i)
  have heq : position y = t := by
    funext i
    rw [position,div_eq_iff scale_pos.ne']
    unfold y
    ring
  have e := hu y ⟨hy,(identities y).mpr (heq.symm ▸ hc)⟩
  exact heq.symm.trans (congrArg position e)

theorem radius_bounds {t : Vec 26} (ht : Enclosed t) :
    (2.213866846133286448840042886874505350034675067281832371153615 : ℝ) < t 25 ∧
    t 25 < 2.213866846133286448840042886874505350034675067281832371153616 := by
  have h := abs_le.mp (ht 25)
  change -1 ≤ (100000000000000000000000000000000000000000000000000000000000000000:ℝ)*t 25 - 221386684613328644884004288687450535003467506728183237115361521266 ∧
    (100000000000000000000000000000000000000000000000000000000000000000:ℝ)*t 25 - 221386684613328644884004288687450535003467506728183237115361521266 ≤ 1 at h
  constructor <;> linarith

end
end ElevenRoot
