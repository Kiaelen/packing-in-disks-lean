module
public import PressureSAT
public import PressureLead
@[expose] public section

/-! ## A coupled lower bound on the price at the two ends of a gap -/
namespace ElevenPilot.Pressure
open Real Twelve
noncomputable section

structure Tight (q : Square) : Prop extends Regular q where
  lower : 7/10 ≤ q.a+q.b ∨ 27/40 ≤ q.a+q.b ∧ 3/10 ≤ q.a
  upper : q.a+q.b ≤ 11/10
  turn : Retreat q.a q.b

theorem Tight.lead (p : ℤ) {q : Square} {b : Bool} (h : Tight (face q b)) :
    Lead (Ledger.price ⟨100400,70400,22500,p⟩) (mirror q)
      (axis b+rate*((face q b).a+1/2)) := by
  cases b
  · change Tight q at h
    change Lead _ _ (0+rate*(q.a+1/2))
    rw [zero_add]
    apply lead_zero_of p (q:=mirror q)
    · exact h.x
    · simpa only [mirror,neg_neg] using h.y
    · exact h.X
    · simpa only [mirror,neg_neg] using h.Y
    · simpa only [mirror,sub_neg_eq_add] using h.lower
    · simpa only [mirror,sub_neg_eq_add] using h.upper
    · simpa only [mirror,neg_neg] using h.turn
  · change Tight (Three.turn q) at h
    change Lead _ _ (π/2+rate*(-q.b+1/2))
    apply lead_quarter_of p (q:=mirror q)
    · exact h.x
    · exact h.y
    · exact h.X
    · exact h.Y
    · simpa only [mirror,Three.turn,add_comm q.a] using h.lower
    · simpa only [mirror,Three.turn,add_comm q.a] using h.upper
    · exact h.turn

theorem Tight.lift {q : Square} {b : Bool} (h : Tight (face q b)) (k : ℤ) :
    Tight (face (jump q k) b) := by
  cases b <;>
    exact ⟨⟨h.x,h.y,h.X,h.Y,h.sum⟩,h.lower,h.upper,h.turn⟩

theorem Tight.lead_forward (p : ℤ) {t : Square} {c : Bool}
    (h : Tight (face (mirror t) c)) :
    Lead (Ledger.price ⟨100400,70400,22500,p⟩) t
      (axis c+rate*((face (mirror t) c).a+1/2)) := by
  have ht : mirror (mirror t) = t := by simp only [mirror,neg_neg]
  have hh := @Tight.lead p (mirror t) c h
  rw [ht] at hh
  exact @hh

/-- A pair of certified endpoint charges with a guaranteed total. -/
def Charged (p : ℤ) (q t : Square) (z : ℝ) : Prop :=
  ∃ x y : ℝ, Lead (Ledger.price ⟨100400,70400,22500,p⟩) (mirror (jump q 1)) x ∧
    Lead (Ledger.price ⟨100400,70400,22500,p⟩) t y ∧ z ≤ t.θ-q.θ+x+y

theorem charged (p : ℤ) {q t : Square} {b c : Bool}
    (hd : ∀ z, q.inside z → ¬t.inside z) (hq : Tight (face q b))
    (ht : Tight (face (mirror t) c)) (ha : |t.θ-q.θ+axis b+axis c-π| ≤ π/4) :
    Charged p q t (π+2*rate) := by
  have hk := sat_price hd hq.toRegular ht.toRegular ha
  refine ⟨_,_,(hq.lift 1).lead p,ht.lead_forward p,?_⟩
  have he : (face (jump q 1) b).a=(face q b).a := by cases b <;> rfl
  rw [he]
  linarith only [hk]

end
end ElevenPilot.Pressure
