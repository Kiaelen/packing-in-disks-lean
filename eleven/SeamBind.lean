module
public import SeamLane
public import Soft233Scheme
public import PressureGap
@[expose] public section

/-! # Binding the seam to a packing, including either sign of the separator -/
namespace ElevenPilot.Pressure.Seam
open Real Twelve StarterPanel
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

variable {q t u : Square} {O : Fin 8 → Square} {s z w a r : ℝ} {b c : Bool}

theorem occupy_band (h : Band t q 6)
    (ht : Lead (Ledger.price Soft233.table.terms) t z)
    (hq : Lead (Ledger.price Soft233.table.terms) (mirror q) w)
    (sum : π ≤ t.θ+z+((mirror q).θ+w)+tick 167840)
    (he : Divider (h.site 2) (h.site 3) a r) (hr : 0 ≤ r) :
    Occupied (h.site 3) (t.θ+z) :=
  occupy (h.norm 3) (h.outer 3) (h.far 3) (focus_of_band Soft233.checked
    Soft233.cleared recorded sign_exclusion h ht hq sum he hr)

theorem choose (h : Band t q 6)
    (ht : Lead (Ledger.price Soft233.table.terms) t z)
    (hq : Lead (Ledger.price Soft233.table.terms) (mirror q) w)
    (sum : π ≤ t.θ+z+((mirror q).θ+w)+tick 167840) :
    Occupied (h.site 3) (t.θ+z) ∨ Occupied (mirror (h.site 2)) ((mirror q).θ+w) := by
  obtain ⟨a,r,he⟩ := h.split_line 2 3 (by decide)
  rcases le_total 0 r with hr|hr
  · exact .inl (occupy_band h ht hq sum he hr)
  right
  have h₂ : Divider (h.reflect.site 2) (h.reflect.site 3) (π-a) (-r) :=
    ⟨he.enter.mirror.support,he.exit.mirror.support,by rw [abs_neg]; exact he.height,
      he.exit.mirror.lift,he.enter.mirror.lift⟩
  have hm : mirror (mirror t) = t := by simp only [mirror,neg_neg]
  have h₁ : Lead (Ledger.price Soft233.table.terms) (mirror (mirror t)) z := by
    rw [hm]; exact ht
  exact occupy_band h.reflect hq h₁ (by rw [hm]; linarith only [sum]) h₂
    (neg_nonneg.mpr hr)

def fee (q : Square) (b : Bool) := axis b+rate*((Pressure.face q b).a+1/2)
def time (t : Square) (c : Bool) := t.θ+fee (mirror t) c
def residual (q t : Square) (b c : Bool) :=
  t.θ-q.θ+fee q b+fee (mirror t) c-(π+2*rate)

structure GapInfo (q t : Square) (b c : Bool) : Prop where
  left : Tight (Pressure.face q b)
  right : Tight (Pressure.face (mirror t) c)
  aligned : |t.θ-q.θ+axis b+axis c-π| ≤ π/4
  cost : 0 ≤ residual q t b c ∧ residual q t b c ≤ tick 2048

structure Beside (u o : Square) (z : ℝ) : Prop where
  occupies : Occupied o z
  prior : direction u ≤ direction o
  separated : ∀ p, u.inside p → ¬o.inside p

theorem Beside.avoids {o : Square} (h : Beside u o z) (i : ℕ) (hi : i < 12) :
    ¬u.inside ((pin i).place z) := fun hh => h.separated _ hh (h.occupies.contains i hi)

theorem Beside.heading {o : Square} (h : Beside u o z) : direction u-z ≤ tick 18432 :=
  by linarith only [h.prior,h.occupies.sector.2]

theorem bind (h : ThreeCore q t u O s 2 3 3) (hs : s ≤ R^2)
    (hq : Tight (Pressure.face q b)) (ht : Tight (Pressure.face (mirror t) c))
    (he : |t.θ-q.θ+axis b+axis c-π| ≤ π/4) :
    GapInfo q t b c ∧
      (Beside u (O 5) (time t c) ∨
       Beside (mirror u) (mirror (O 4)) (-q.θ-2*π+fee q b)) := by
  let H : Band t (jump q 1) 6 := h.tqBand hs
  have hl : Lead (Ledger.price Soft233.table.terms) t (fee (mirror t) c) :=
    ht.lead_forward (-850000)
  have hr : Lead (Ledger.price Soft233.table.terms) (mirror (jump q 1)) (fee q b) := by
    unfold fee
    rw [← show (Pressure.face (jump q 1) b).a=(Pressure.face q b).a by cases b <;> rfl]
    exact (hq.lift 1).lead (-850000)
  have hd : 0 ≤ residual q t b c := by
    have hk := sat_price h.cycle.1.separated hq.toRegular ht.toRegular he
    unfold residual fee
    linarith only [hk]
  have hu : residual q t b c ≤ tick 2048 := by
    have hh := Soft233.bound H hl hr
    norm_num [residual,rate,tick,turnUnit] at hh ⊢
    linarith only [hh]
  refine ⟨⟨hq,ht,he,hd,hu⟩,?_⟩
  have hsum : π ≤ t.θ+fee (mirror t) c+((mirror (jump q 1)).θ+fee q b)+tick 167840 := by
    norm_num [mirror,jump,residual,rate,tick,turnUnit] at hd ⊢
    linarith only [hd]
  have p := choose H hl hr hsum
  change Occupied (jump (O 5) 0) (time t c) ∨
    Occupied (mirror (jump (O 4) 0)) ((mirror (jump q 1)).θ+fee q b) at p
  rw [jump_zero,jump_zero,
    show (mirror (jump q 1)).θ = -q.θ-2*π by simp [mirror,jump]; ring] at p
  rcases p with p|p
  · exact .inl ⟨p,not_lt.mp (fun v => absurd ((h.beforeU 5).mp v) (by decide)),h.uo 5⟩
  · refine .inr ⟨p,?_,sep_mirror (h.uo 4)⟩
    rw [direction_mirror,direction_mirror,neg_le_neg_iff]
    exact ((h.beforeU 4).mpr (by decide)).le

end
end ElevenPilot.Pressure.Seam
