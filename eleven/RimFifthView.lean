module
public import RimFifth
@[expose] public section

/-! ## The central separator selects the stronger fifth-square strip -/
namespace ElevenPilot.Clearing.Fifth
open Real Twelve Pressure Pressure.Rim StarterPanel Ledger
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {D T : Ledger} {A : ArrayRates} {i : ℕ} {k : Bool} {q t o : Square}
    {a r s w z : ℝ}

theorem signed (ha : recorded A D T=true) (hd : D.verify=true)
    (hb : π ≤ z+w+tick 167840)
    (hi : D.frame.Fits r i) (ht : |r| ≤ 1157/1000)
    (hs : k=true → 0 ≤ r)
    (hl : tick (value D i k)+phase R (-r) ≤ a-z)
    (hr : tick (reverse D T i k)+phase R r ≤ π-a-w) :
    -1 ≤ r ∧ Rim.Fits (A.leaf D i) (side k) r (a-z) := by
  obtain ⟨h₁,h₂,h₃⟩ := facts hd ht hi
  have active₁ : active D T i k=true := by
    rw [active,decide_eq_true_eq]
    constructor
    · intro hk
      have h := (hs hk)
      apply Int.cast_nonpos (R:=ℝ) |>.mp
      unfold level at h₂
      linarith only [h₂,h]
    · apply (Int.cast_le (R:=ℝ)).mp
      apply (mul_le_mul_iff_left₀ turnUnit_pos).mp
      unfold tick at *
      push_cast at *
      linarith only [hl,hr,hb,h₃]
  rw [recorded,Bool.and_eq_true] at ha
  have g := each_sound ha.1 i hi.1
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at g
  have h₄ : lane (A.leaf D i) D T i k=true := by cases k; exact g.2; exact g.1.2
  simp only [lane,active₁,Bool.not_true,Bool.false_or,decide_eq_true_eq] at h₄
  have h₅ := (level_mono g.1.1.1).trans h₁
  have h₆ := (Rebate.down_ok g.1.1.2).trans (phase_le (by norm_num [R]) h₂)
  refine ⟨?_,h₅,(tick_mono h₄.2).trans ?_⟩
  · have hv := (level_mono h₄.1).trans h₅
    norm_num [level] at hv
    exact hv
  · rw [show ∀ j k, tick (j+k)=tick j+tick k by intros; simp [tick,add_mul]]
    exact (add_le_add le_rfl h₆).trans hl

theorem focus (ha : recorded A D T=true) (hd : D.verify=true) (hc : D.Cleared D.depth 1 1)
    (hv : valid D T=true) (hx : T.Cleared T.depth 1 1)
    (h : Band t q 6)
    (ht : Lead (Ledger.price D.terms) t z) (hq : Lead (Ledger.price D.terms) (mirror q) w)
    (sum : π ≤ t.θ+z+((mirror q).θ+w)+tick 167840)
    (he : Divider (h.site 2) (h.site 3) a r) (hs : 0 ≤ r) :
    View A D (h.site 3) (t.θ+z) := by
  constructor
  · obtain ⟨j,hi⟩ := cover hd he.height
    have p := Ledger.three hd hc h ht he.exit he.height hi
    have q₀ : Outgoing (h.reflect.site 2) (π-a) (-r) := he.enter.mirror
    have v := Ledger.three hd hc h.reflect hq q₀ (by rw [abs_neg]; exact he.height) hi.flip
    refine ⟨j,a,r,hi.1,he.enter,signed (k:=true) ha hd sum hi he.height (fun _ => hs) ?_ ?_⟩
    · simp only [value,ArchRates,↓reduceIte] at p ⊢
      linarith only [p]
    · simp only [reverse,ArchRates,neg_neg,↓reduceIte] at v ⊢
      linarith only [v]
  · obtain ⟨b,u,h₀⟩ := h.split_line 3 4 (by decide)
    obtain ⟨j,hi⟩ := cover hd h₀.height
    have p := Rim.four (s:=true) hd hc hv hx h ht hq sum he hs h₀.exit h₀.height hi
    have q₀ : Outgoing (h.reflect.site 1) (π-b) (-u) := h₀.enter.mirror
    have v := Ledger.two hd hc h.reflect hq q₀ (by rw [abs_neg]; exact h₀.height) hi.flip
    have hs₀ : π ≤ (-(t.θ+z)+tick 16480)+(t.θ+z)+tick 167840 := by
      norm_num [tick,turnUnit]; linarith
    refine ⟨_,π-b,-u,hi.flip.1,h₀.exit.mirror,signed (k:=false) ha hd hs₀ hi.flip
      (by rw [abs_neg]; exact h₀.height) (by simp) ?_ ?_⟩
    · simp only [value,ArchRates,neg_neg,Bool.false_eq_true,↓reduceIte] at v ⊢
      norm_num [tick,turnUnit] at sum v ⊢
      linarith only [v,sum]
    · simp only [reverse,Panel.rev_rev hi.1,Bool.false_eq_true,↓reduceIte,output] at p ⊢
      linarith only [p]

theorem sign_unique (h : Band t q 6)
    (ht : Lead (Ledger.price Soft233.table.terms) t z)
    (hq : Lead (Ledger.price Soft233.table.terms) (mirror q) w)
    (sum : π ≤ t.θ+z+((mirror q).θ+w)+tick 167840)
    (he : Divider (h.site 2) (h.site 3) a r)
    (h₄ : Track.Four (h.site 2) (t.θ+z)) : 0 ≤ r := by
  by_contra! hn
  have h₂ : Divider (h.reflect.site 2) (h.reflect.site 3) (π-a) (-r) :=
    ⟨he.enter.mirror.support,he.exit.mirror.support,by rw [abs_neg]; exact he.height,
      he.exit.mirror.lift,he.enter.mirror.lift⟩
  have hm : mirror (mirror t)=t := by simp only [mirror,neg_neg]
  have h₁ : Lead (Ledger.price Soft233.table.terms) (mirror (mirror t)) z := by
    rw [hm]; exact ht
  have hr : π ≤ (mirror q).θ+w+((mirror (mirror t)).θ+z)+tick 167840 := by
    rw [hm]; linarith only [sum]
  have e : Seam.Occupied (mirror (h.site 2)) ((mirror q).θ+w) :=
    Seam.occupy_band h.reflect hq h₁ hr h₂ (neg_nonneg.mpr hn.le)
  have p := e.fifth_bounds
  have x := p.x
  have y := p.y
  have l := h₄.y
  have u := h₄.Y
  norm_num [Track.fence] at l u
  unfold Seam.fifth Seam.face at x y
  by_cases hpos : (mirror (h.site 2)).b ≤ 0
  · rw [ite_eq_left hpos] at y
    simp only [mirror,neg_neg] at y
    linarith only [y,u]
  · rw [ite_eq_right hpos] at x
    simp only [mirror] at x
    linarith only [x,l]

end
end ElevenPilot.Clearing.Fifth
