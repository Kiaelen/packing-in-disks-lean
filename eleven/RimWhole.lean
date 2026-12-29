module
public import RimSharper
public import RimMiddle6
public import RimMiddle3
public import RimMiddle4
@[expose] public section

/-!
# All outer strips of the long band with a common sign choice

Angles of unreflected sites are measured from τ, the forward price of
the initial anchor. Reversing the chosen band exchanges τ and τ′. In
either case the sum is in [16480,18528] angle units.
-/
namespace ElevenPilot.Pressure.Rim.Track
open Real Twelve StarterPanel
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

abbrev Three (o : Square) (z : ℝ) := Region (fence .three) (positive o) z
abbrev Four (o : Square) (z : ℝ) := Region (fence .four) o z
abbrev Six (o : Square) (z : ℝ) := Region (fence .six) o z

structure Strip (u o₂ o₃ o₄ o₅ o₆ o₇ : Square) (z w : ℝ) : Prop where
  first : First o₂ z
  two : Two (mirror o₂) w
  three : Three o₃ z
  thick : Thick (positive o₃)
  four : Four o₄ z
  five : Seam.Beside u o₅ z
  six : Six o₆ z
  seven : Seven o₇ z

def Whole (q t u : Square) (O : Fin 8 → Square) (b c : Bool) : Prop :=
  Strip u (O 2) (O 3) (O 4) (O 5) (O 6) (O 7) (Seam.time t c) (reverseTime q b) ∨
  Strip (mirror u) (mirror (O 7)) (mirror (O 6)) (mirror (O 5)) (mirror (O 4))
    (mirror (O 3)) (mirror (O 2)) (reverseTime q b) (Seam.time t c)

variable {q t u o : Square} {O : Fin 8 → Square} {s z w a r : ℝ} {b c : Bool}

theorem positive_inside (o : Square) (p : Twelve.Point) :
    (positive o).inside p ↔ o.inside p := by
  unfold positive
  split
  · exact Twelve.Three.turn_inside o p
  · rfl

theorem positive_far (o : Square) : (positive o).far = o.far := by
  unfold positive
  split
  · simp only [Square.far,Twelve.Three.turn,abs_neg,add_comm]
  · rfl

theorem clocks (g : Seam.GapInfo q t b c) :
    tick 16480 ≤ Seam.time t c + reverseTime q b ∧
    Seam.time t c + reverseTime q b ≤ tick 18528 := by
  obtain ⟨hl,hu⟩ := g.cost
  norm_num [reverseTime,Seam.time,Seam.residual,rate,tick,turnUnit] at hl hu ⊢
  constructor <;> linarith only [hl,hu]

theorem strip (h : Band t q 6)
    (ht : Lead (Ledger.price Soft233.table.terms) t z)
    (hq : Lead (Ledger.price Soft233.table.terms) (mirror q) w)
    (sum : π ≤ t.θ+z+((mirror q).θ+w)+tick 167840)
    (he : Divider (h.site 2) (h.site 3) a r) (hs : 0 ≤ r)
    (h₀ : direction u ≤ direction (h.site 3))
    (h₁ : ∀ p, u.inside p → ¬(h.site 3).inside p) :
    Strip u (h.site 0) (h.site 1) (h.site 2) (h.site 3) (h.site 4) (h.site 5)
      (t.θ+z) ((mirror q).θ+w) := by
  have h₂ : Divider (h.reflect.site 2) (h.reflect.site 3) (π-a) (-r) :=
    ⟨he.enter.mirror.support,he.exit.mirror.support,by rw [abs_neg]; exact he.height,
      he.exit.mirror.lift,he.enter.mirror.lift⟩
  have hm : mirror (mirror t)=t := by simp only [mirror,neg_neg]
  have hl : Lead (Ledger.price Soft233.table.terms) (mirror (mirror t)) z := by
    rw [hm]; exact ht
  have hr : π ≤ (mirror q).θ+w+((mirror (mirror t)).θ+z)+tick 167840 := by
    rw [hm]; linarith only [sum]
  have end₇ := last_view (s:=true) Soft233.checked Soft233.cleared checked Out233.cleared
    h ht hq sum he hs
  have end₂ := last_view (s:=false) Soft233.checked Soft233.cleared checked Out233.cleared
    h.reflect hq hl hr h₂ (neg_nonpos.mpr hs)
  obtain ⟨f₆,f₃,f₄⟩ := visible Soft233.checked Soft233.cleared checked Out233.cleared
    h ht hq sum he hs
  exact ⟨first h ht sum end₂,Rim.two (h.reflect.norm 5) (h.reflect.outer 5) (h.reflect.far 5) end₂,
    verify_sound recorded3 Soft233.checked (h.norm 1) (h.outer 1) (h.far 1) f₃
      (initial (h.norm 1) (h.outer 1) (h.far 1)) run3,
    dense3 recorded3 Soft233.checked (h.norm 1) (h.outer 1) (h.far 1) f₃
      (initial (h.norm 1) (h.outer 1) (h.far 1)) run3 radial3,
    verify_sound recorded4 Soft233.checked (h.norm 2) (h.outer 2) (h.far 2) f₄
      (initial (h.norm 2) (h.outer 2) (h.far 2)) run4,
    ⟨Seam.occupy_band h ht hq sum he hs,h₀,h₁⟩,
    verify_sound recorded6 Soft233.checked (h.norm 4) (h.outer 4) (h.far 4) f₆
      (initial (h.norm 4) (h.outer 4) (h.far 4)) run6,
    Rim.seven (h.norm 5) (h.outer 5) (h.far 5) end₇⟩

theorem whole (h : ThreeCore q t u O s 2 3 3) (hs : s ≤ R^2)
    (g : Seam.GapInfo q t b c) : Whole q t u O b c := by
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
  have hu : (mirror (jump q 1)).θ+Seam.fee q b=reverseTime q b := by
    simp [reverseTime,mirror,jump]; ring
  have h₀ : H.site 0=O 2 := jump_zero (O 2)
  have h₁ : H.site 1=O 3 := jump_zero (O 3)
  have h₂ : H.site 2=O 4 := jump_zero (O 4)
  have h₃ : H.site 3=O 5 := jump_zero (O 5)
  have h₄ : H.site 4=O 6 := jump_zero (O 6)
  have h₅ : H.site 5=O 7 := jump_zero (O 7)
  obtain ⟨a,r,he⟩ := H.split_line 2 3 (by decide)
  rcases le_total 0 r with hv|hv
  · have hd : direction u ≤ direction (H.site 3) := by
      rw [h₃]
      exact not_lt.mp (fun v => absurd ((h.beforeU 5).mp v) (by decide))
    have p := strip H hl hr hsum he hv hd (by rw [h₃]; exact h.uo 5)
    rw [hu,h₀,h₁,h₂,h₃,h₄,h₅] at p
    exact .inl p
  · have e : Divider (H.reflect.site 2) (H.reflect.site 3) (π-a) (-r) :=
      ⟨he.enter.mirror.support,he.exit.mirror.support,by rw [abs_neg]; exact he.height,
        he.exit.mirror.lift,he.enter.mirror.lift⟩
    have hm : mirror (mirror t)=t := by simp only [mirror,neg_neg]
    have hl' : Lead (Ledger.price Soft233.table.terms) (mirror (mirror t))
        (Seam.fee (mirror t) c) := by rw [hm]; exact hl
    have hd : direction (mirror u) ≤ direction (H.reflect.site 3) := by
      change _ ≤ direction (mirror (H.site 2))
      rw [h₂,direction_mirror,direction_mirror,neg_le_neg_iff]
      exact ((h.beforeU 4).mpr (by decide)).le
    have hp : ∀ p, (mirror u).inside p → ¬(H.reflect.site 3).inside p := by
      change ∀ p, (mirror u).inside p → ¬(mirror (H.site 2)).inside p
      rw [h₂]
      exact sep_mirror (h.uo 4)
    have p := strip H.reflect hr hl' (by rw [hm]; linarith only [hsum]) e
      (neg_nonneg.mpr hv) hd hp
    change Strip (mirror u) (mirror (H.site 5)) (mirror (H.site 4)) (mirror (H.site 3))
      (mirror (H.site 2)) (mirror (H.site 1)) (mirror (H.site 0))
      ((mirror (jump q 1)).θ+Seam.fee q b) ((mirror (mirror t)).θ+Seam.fee (mirror t) c) at p
    rw [hm,hu,h₀,h₁,h₂,h₃,h₄,h₅] at p
    exact .inr p

theorem restriction (h : ThreeCore q t u O s 2 3 3) (hs : s ≤ R^2) :
    ∃ b c, Seam.GapInfo q t b c ∧ Whole q t u O b c := by
  obtain ⟨b,c,hq,ht,he⟩ := Short.regular h hs
  have g := (Seam.bind h hs hq ht he).1
  exact ⟨b,c,g,whole h hs g⟩

end
end ElevenPilot.Pressure.Rim.Track
