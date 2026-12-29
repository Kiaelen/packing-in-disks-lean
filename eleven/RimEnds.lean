module
public import RimUpper
public import RimTests
public import SeamBind
public import TurnRegular
@[expose] public section

/-! ## One sign choice simultaneously controls the seam and both end squares -/
namespace ElevenPilot.Pressure.Rim
open Real Twelve StarterPanel
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

structure Seven (o : Square) (z : ℝ) : Prop where
  x : 13/10 ≤ o.a
  X : o.a ≤ 163/100
  y : 12/100 ≤ o.b
  Y : o.b ≤ 77/100
  sum : 17/10 ≤ o.a+o.b
  low : tick 64512 ≤ o.θ-z
  high : o.θ-z ≤ tick 97280
  incoming : tick 83820 ≤ o.θ-z+83/100*(o.b-3975295/10000000)
  outgoing : o.θ-z ≤ rate*(o.a-1/2)-tick 16480

structure Two (o : Square) (z : ℝ) : Prop where
  x : 13/10 ≤ o.a
  y : -15/100 ≤ o.b
  Y : o.b ≤ 72/100
  low : tick 71680 ≤ o.θ-z
  high : o.θ-z ≤ tick 103424

variable {q t u o : Square} {O : Fin 8 → Square} {s z w a r : ℝ} {b c : Bool}

theorem seven (hn : Normalized o) (ho : ¬Inner o) (hf : o.far ≤ R^2)
    (he : EndView Soft233.table Out233.table o z true) : Seven o z := by
  have hw := verify_sound chart_ok Soft233.checked hn ho hf he (initial hn ho hf) run7
  have h₁ := affine_lower chart_ok Soft233.checked hn ho he hw
  have h₂ := affine_upper rfl hn ho he hw
  simp only [Window,↓reduceIte] at hw
  obtain ⟨l,u,l',u',d,p,k⟩ := hw
  exact ⟨l,u,l',u',d,p,k,h₁,h₂⟩

theorem two (hn : Normalized o) (ho : ¬Inner o) (hf : o.far ≤ R^2)
    (he : EndView Soft233.table Out233.table o z false) : Two o z := by
  have h := verify_sound chart_ok Soft233.checked hn ho hf he (initial hn ho hf) run2
  simp only [Window,Bool.false_eq_true,↓reduceIte] at h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩

theorem either_side (h : Band t q 6)
    (ht : Lead (Ledger.price Soft233.table.terms) t z)
    (hq : Lead (Ledger.price Soft233.table.terms) (mirror q) w)
    (sum : π ≤ t.θ+z+((mirror q).θ+w)+tick 167840) :
    (Seam.Occupied (h.site 3) (t.θ+z) ∧ Seven (h.site 5) (t.θ+z) ∧
      Two (mirror (h.site 0)) ((mirror q).θ+w)) ∨
    (Seam.Occupied (mirror (h.site 2)) ((mirror q).θ+w) ∧
      Seven (mirror (h.site 0)) ((mirror q).θ+w) ∧ Two (h.site 5) (t.θ+z)) := by
  obtain ⟨a,r,he⟩ := h.split_line 2 3 (by decide)
  have h₂ : Divider (h.reflect.site 2) (h.reflect.site 3) (π-a) (-r) :=
    ⟨he.enter.mirror.support,he.exit.mirror.support,by rw [abs_neg]; exact he.height,
      he.exit.mirror.lift,he.enter.mirror.lift⟩
  have hm : mirror (mirror t)=t := by simp only [mirror,neg_neg]
  have h₁ : Lead (Ledger.price Soft233.table.terms) (mirror (mirror t)) z := by
    rw [hm]; exact ht
  have hr : π ≤ (mirror q).θ+w+((mirror (mirror t)).θ+z)+tick 167840 := by
    rw [hm]
    linarith only [sum]
  have left (s : Bool) (hs : sign s r) :=
    last_view Soft233.checked Soft233.cleared checked Out233.cleared h ht hq sum he hs
  have right (s : Bool) (hs : sign s (-r)) :=
    last_view Soft233.checked Soft233.cleared checked Out233.cleared h.reflect hq h₁ hr h₂ hs
  rcases le_total 0 r with h₀|h₀
  · exact .inl ⟨Seam.occupy_band h ht hq sum he h₀,
      seven (h.norm 5) (h.outer 5) (h.far 5) (left true h₀),
      two (h.reflect.norm 5) (h.reflect.outer 5) (h.reflect.far 5) (right false (neg_nonpos.mpr h₀))⟩
  · exact .inr ⟨Seam.occupy_band h.reflect hq h₁ hr h₂ (neg_nonneg.mpr h₀),
      seven (h.reflect.norm 5) (h.reflect.outer 5) (h.reflect.far 5) (right true (neg_nonneg.mpr h₀)),
      two (h.norm 5) (h.outer 5) (h.far 5) (left false h₀)⟩

def reverseTime (q : Square) (b : Bool) := -q.θ-2*π+Seam.fee q b

def Ends (q t u : Square) (O : Fin 8 → Square) (b c : Bool) : Prop :=
  (Seam.Beside u (O 5) (Seam.time t c) ∧ Seven (O 7) (Seam.time t c) ∧
    Two (mirror (O 2)) (reverseTime q b)) ∨
  (Seam.Beside (mirror u) (mirror (O 4)) (reverseTime q b) ∧
    Seven (mirror (O 2)) (reverseTime q b) ∧ Two (O 7) (Seam.time t c))

theorem ends (h : ThreeCore q t u O s 2 3 3) (hs : s ≤ R^2)
    (g : Seam.GapInfo q t b c) : Ends q t u O b c := by
  let H : Band t (jump q 1) 6 := h.tqBand hs
  have hl : Lead (Ledger.price Soft233.table.terms) t (Seam.fee (mirror t) c) :=
    g.right.lead_forward (-850000)
  have hr : Lead (Ledger.price Soft233.table.terms) (mirror (jump q 1)) (Seam.fee q b) := by
    unfold Seam.fee
    rw [← show (Pressure.face (jump q 1) b).a=(Pressure.face q b).a by cases b <;> rfl]
    exact (g.left.lift 1).lead (-850000)
  have hsum : π ≤ t.θ+Seam.fee (mirror t) c+
      ((mirror (jump q 1)).θ+Seam.fee q b)+tick 167840 := by
    have hd := g.cost.1
    norm_num [mirror,jump,Seam.residual,rate,tick,turnUnit] at hd ⊢
    linarith only [hd]
  have p := either_side H hl hr hsum
  have hu : (mirror (jump q 1)).θ+Seam.fee q b=reverseTime q b := by
    simp [reverseTime,mirror,jump]; ring
  rw [hu] at p
  have h₀ : H.site 0=O 2 := jump_zero (O 2)
  have h₂ : H.site 2=O 4 := jump_zero (O 4)
  have h₃ : H.site 3=O 5 := jump_zero (O 5)
  have h₅ : H.site 5=O 7 := jump_zero (O 7)
  rw [h₀,h₂,h₃,h₅] at p
  rcases p with ⟨p,a,d⟩|⟨p,a,d⟩
  · exact .inl ⟨⟨p,not_lt.mp (fun v => absurd ((h.beforeU 5).mp v) (by decide)),h.uo 5⟩,a,d⟩
  · refine .inr ⟨⟨p,?_,sep_mirror (h.uo 4)⟩,a,d⟩
    rw [direction_mirror,direction_mirror,neg_le_neg_iff]
    exact ((h.beforeU 4).mpr (by decide)).le

theorem restriction (h : ThreeCore q t u O s 2 3 3) (hs : s ≤ R^2) :
    ∃ b c, Seam.GapInfo q t b c ∧ Ends q t u O b c := by
  obtain ⟨b,c,hq,ht,he⟩ := Short.regular h hs
  have g := (Seam.bind h hs hq ht he).1
  exact ⟨b,c,g,ends h hs g⟩

end
end ElevenPilot.Pressure.Rim
