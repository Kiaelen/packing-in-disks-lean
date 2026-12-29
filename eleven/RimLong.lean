module
public import RimAttach
@[expose] public section

/-! ## Profile evaluation at the last outer square -/
namespace ElevenPilot.Pressure.Rim
open Real Twelve StarterPanel Ledger
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {q t o : Square} {D T : Ledger} {s : Bool} {a r z w : ℝ} {i : ℕ}

def active (D T : Ledger) (i : ℕ) (s : Bool) : Prop :=
  output (T.leaf i) s true+(D.leaf (D.frame.rev i)).e+joint D i ≤ 167840

structure EndView (D T : Ledger) (o : Square) (z : ℝ) (s : Bool) : Prop where
  first : ∃ i a t, D.frame.Fits t i ∧ |t| ≤ 1157/1000 ∧ Incoming o a t ∧ active D T i s ∧
    tick (output (T.leaf i) s true)+phase R (-t) ≤ a-z
  last : ∃ b w, -1/2 < w ∧ w ≤ 1157/1000 ∧ Incoming (mirror o) b w ∧
    -price D.terms w ≤ b+z-tick 16480

theorem cover (hd : D.verify=true) (hr : |r| ≤ 1157/1000) : ∃ i, D.frame.Fits r i := by
  rw [Ledger.verify,Bool.and_eq_true,Bool.and_eq_true] at hd
  exact Panel.cover hd.1.1 hr

theorem prev_three (hd : D.verify=true) (hc : D.Cleared D.depth 1 1)
    (hv : valid D T=true)
    (h : Band t q 6)
    (ht : Lead (price D.terms) t z) (hq : Lead (price D.terms) (mirror q) w)
    (sum : π ≤ t.θ+z+((mirror q).θ+w)+tick 167840)
    (he : Divider (h.site 2) (h.site 3) a r) (hs : sign s r)
    (hi : D.frame.Fits r i) : In (T.leaf i) s false r (a-(t.θ+z)) := by
  have h₁ := Ledger.three hd hc h ht he.exit he.height hi
  have h₂ : Outgoing (h.reflect.site 2) (π-a) (-r) := he.enter.mirror
  have h₃ := Ledger.three hd hc h.reflect hq h₂ (by rw [abs_neg]; exact he.height) hi.flip
  apply produce hd hv he.height hi (fun _ => hs)
  · change (ArchRates (D.leaf i) r).three ≤ _
    linarith only [h₁]
  · simp only [back,ArchRates,Bool.false_eq_true,↓reduceIte,neg_neg] at h₃ ⊢
    linarith only [h₃,sum]

theorem four (hd : D.verify=true) (hc : D.Cleared D.depth 1 1)
    (hv : valid D T=true) (hx : T.Cleared T.depth 1 1)
    (h : Band t q 6)
    (ht : Lead (price D.terms) t z) (hq : Lead (price D.terms) (mirror q) w)
    (sum : π ≤ t.θ+z+((mirror q).θ+w)+tick 167840)
    (he : Divider (h.site 2) (h.site 3) a r) (hs : sign s r)
    {b y : ℝ} (hb : Outgoing (h.site 3) b y) (hy : |y| ≤ 1157/1000)
    (hj : D.frame.Fits y i) :
    tick (output (T.leaf i) s false)+phase R (-y) ≤ b-(t.θ+z) := by
  obtain ⟨j,hi⟩ := cover hd he.height
  have h₁ := prev_three hd hc hv h ht hq sum he hs hi
  have h₂ := advance hd hv hx (h.norm 3) (h.outer 3) (h.far 3) he.enter hb hi hj hy h₁
  linarith only [h₂]

theorem five (hd : D.verify=true) (hc : D.Cleared D.depth 1 1)
    (hv : valid D T=true) (hx : T.Cleared T.depth 1 1)
    (h : Band t q 6)
    (ht : Lead (price D.terms) t z) (hq : Lead (price D.terms) (mirror q) w)
    (sum : π ≤ t.θ+z+((mirror q).θ+w)+tick 167840)
    (he : Divider (h.site 2) (h.site 3) a r) (hs : sign s r)
    {b y : ℝ} (hb : Outgoing (h.site 4) b y) (hy : |y| ≤ 1157/1000)
    (hj : D.frame.Fits y i) :
    tick (output (T.leaf i) s true)+phase R (-y) ≤ b-(t.θ+z) := by
  obtain ⟨c,u,h₀⟩ := h.split_line 3 4 (by decide)
  obtain ⟨j,hi⟩ := cover hd h₀.height
  have h₁ := four hd hc hv hx h ht hq sum he hs h₀.exit h₀.height hi
  have h₂ : Outgoing (h.reflect.site 1) (π-c) (-u) := h₀.enter.mirror
  have h₃ := Ledger.two hd hc h.reflect hq h₂ (by rw [abs_neg]; exact h₀.height) hi.flip
  have h₄ : In (T.leaf j) s true u (c-(t.θ+z)) := by
    refine produce hd hv h₀.height hi (by simp) h₁ ?_
    simp only [back,ArchRates,↓reduceIte,neg_neg] at h₃ ⊢
    linarith only [h₃,sum]
  have h₅ := advance hd hv hx (h.norm 4) (h.outer 4) (h.far 4) h₀.enter hb hi hj hy h₄
  linarith only [h₅]

theorem last_view (hd : D.verify=true) (hc : D.Cleared D.depth 1 1)
    (hv : valid D T=true) (hx : T.Cleared T.depth 1 1)
    (h : Band t q 6)
    (ht : Lead (price D.terms) t z) (hq : Lead (price D.terms) (mirror q) w)
    (sum : π ≤ t.θ+z+((mirror q).θ+w)+tick 167840)
    (he : Divider (h.site 2) (h.site 3) a r) (hs : sign s r) :
    EndView D T (h.site 5) (t.θ+z) s := by
  constructor
  · obtain ⟨c,u,h₀⟩ := h.split_line 4 5 (by decide)
    obtain ⟨j,hi⟩ := cover hd h₀.height
    have h₁ := five hd hc hv hx h ht hq sum he hs h₀.exit h₀.height hi
    have h₂ : Outgoing (h.reflect.site 0) (π-c) (-u) := h₀.enter.mirror
    have h₃ := Ledger.one hd hc h.reflect hq h₂ (by rw [abs_neg]; exact h₀.height) hi.flip
    refine ⟨j,c,u,hi,h₀.height,h₀.enter,?_,h₁⟩
    unfold active
    have h₄ := (facts hd h₀.height hi).2.2
    apply (Int.cast_le (R:=ℝ)).mp
    apply (mul_le_mul_iff_left₀ turnUnit_pos).mp
    simp only [ArchRates,neg_neg,tick] at h₁ h₃ h₄ sum
    push_cast at *
    linarith only [h₁,h₃,h₄,sum]
  · obtain ⟨b,y,p⟩ := starter h.reflect.left (h.reflect.norm 0) (h.reflect.outer 0)
      (h.reflect.before 0)
    have e := hq (h.reflect.norm 0) (h.reflect.outer 0) (h.reflect.far 0) p
      (h.reflect.range 0).1
    refine ⟨b,y,p.near,p.far,p.enter,?_⟩
    norm_num [tick,turnUnit] at sum ⊢
    linarith only [e,sum]

end
end ElevenPilot.Pressure.Rim
