module
public import RimHeading
public import RimFifthBand
@[expose] public section

/-! ## Assemble the eight-site inequalities from one oriented long band -/
namespace ElevenPilot.Clearing
open Real Twelve Pressure Pressure.Rim StarterPanel
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192

variable {q t Q T u : Square} {z w v : ℝ}

theorem assemble (h : Band t q 6)
    (ht : Lead (Ledger.price Soft233.table.terms) t z)
    (hq : Lead (Ledger.price Soft233.table.terms) (mirror q) w)
    (sum : π ≤ t.θ+z+((mirror q).θ+w)+tick 167840)
    (aT : Aimed t T) (aQ : Aimed q Q)
    (ends : Boost.Ends Q (mirror T) (π+T.θ-Q.θ))
    (clock : t.θ+z=T.θ+rate*(T.a+1/2))
    (wallT : t.far ≤ R^2) (wallU : u.far ≤ R^2) (hu : InnerBounds u)
    (tu : Link t u 0) (lu : Link (h.site 2) u 0)
    (p : Track.Strip u (h.site 0) (h.site 1) (h.site 2) (h.site 3) (h.site 4)
      (h.site 5) (t.θ+z) v) :
    Outside (sites T (h.site 0) (h.site 1) (h.site 2) (h.site 3) (h.site 4) (h.site 5) u) := by
  let F := sites T (h.site 0) (h.site 1) (h.site 2) (h.site 3) (h.site 4) (h.site 5) u
  have cz : origin F=t.θ+z := clock.symm
  have e₃ := Aimed.positive (h.norm 1).large
  have e₅ := Aimed.fifth (h.norm 3).large
  have price := ends.prices4 p.seven (h.far 5)
    (by change _=π-rate*(T.a+1/2)-_; linarith only [clock])
    (fun z a b => h.after 5 z ((aQ.inside z).mp b) a)
  change Outside F
  constructor
  · intro i
    fin_cases i
    · exact aT.far.le.trans wallT
    · exact h.far 0
    · exact e₃.far.le.trans (h.far 1)
    · exact h.far 2
    · exact e₅.far.le.trans (h.far 3)
    · exact h.far 4
    · exact h.far 5
    · exact wallU
  · have b (i : Fin 6) : 1 ≤ (h.site i).a^2+(h.site i).b^2 := not_lt.mp (h.outer i)
    intro i hi hj
    fin_cases i
    · exact False.elim (hi rfl)
    · exact b 0
    · exact (b 1).trans e₃.radial.ge
    · exact b 2
    · exact (b 3).trans e₅.radial.ge
    · exact b 4
    · exact b 5
    · exact False.elim (hj rfl)
  · exact ends.finish
  · exact ends.short.2.2.2
  · exact hu
  · rw [cz]
    exact heading hu lu (h.norm 2) (h.outer 2) p.four p.five.heading
  · rw [cz]; exact p.first
  · rw [cz]; exact p.three
  · exact p.thick
  · rw [cz]; exact p.four
  · rw [cz]; exact p.five.occupies.fifth_bounds
  · rw [cz]; exact Fifth.from_band h ht hq sum p.four
  · rw [cz]; exact p.six
  · rw [cz]; exact p.seven
  · change rate*(2-T.a-(h.site 5).a) ≤ π+T.θ-(h.site 5).θ ∧
      4*(2-T.a-(h.site 5).a) ≤ π+T.θ-(h.site 5).θ
    simp only [mirror] at price
    constructor <;> linarith only [price.1,price.2]
  · exact (Link.zero (h.before 0) (h.range 0).1).transport aT (Aimed.refl _)
  · exact (stepped h 0 1 (by decide)).transport (Aimed.refl _) e₃
  · exact (stepped h 1 2 (by decide)).transport e₃ (Aimed.refl _)
  · exact (stepped h 2 3 (by decide)).transport (Aimed.refl _) e₅
  · exact (stepped h 3 4 (by decide)).transport e₅ (Aimed.refl _)
  · exact stepped h 4 5 (by decide)
  · exact tu.transport aT (Aimed.refl _)
  · exact lu
  · exact (Link.zero p.five.separated p.five.prior).transport (Aimed.refl _) e₅

end
end ElevenPilot.Clearing
