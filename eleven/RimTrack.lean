module
public import RimBox
@[expose] public section

/-!
# Signed partial prices for three internal outer squares

We retain the dependence on the same middle separator throughout.
On both sides of a square, a bin survives only if its cost plus the
cost from the opposite end is within the total angular budget.
-/
namespace ElevenPilot.Pressure.Rim.Track
open Real Twelve StarterPanel Ledger
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

inductive Point
  | six | three | four

inductive Route
  | first (s : Bool)
  | last (s : Bool)
  | forward | reverse

def left : Point → Route
  | .six => .first true
  | .three => .last false
  | .four => .forward

def right : Point → Route
  | .six => .last true
  | .three => .first false
  | .four => .reverse

def price (D T : Ledger) (i : ℕ) : Route → ℤ
  | .first s => output (T.leaf i) s false
  | .last _ => (D.leaf i).e
  | .forward => (D.leaf i).f
  | .reverse => (D.leaf i).g

def opposite (D T : Ledger) (i : ℕ) : Route → ℤ
  | .first _ => (D.leaf (D.frame.rev i)).f
  | .last s => output (T.leaf (D.frame.rev i)) s true
  | .forward => output (T.leaf (D.frame.rev i)) false false
  | .reverse => (D.leaf (D.frame.rev i)).g

def testSign (D : Ledger) (i : ℕ) : Route → Bool
  | .reverse => decide ((D.leaf i).lo ≤ 0)
  | _ => true

def alive (D T : Ledger) (i : ℕ) (r : Route) : Bool :=
  testSign D i r && decide (price D T i r + opposite D T i r + joint D i ≤ 167840)

noncomputable section
variable {q t o : Square} {D T : Ledger} {s : Bool} {a r z w b x y : ℝ} {i : ℕ}
    {k : Route}

def Line (D T : Ledger) (k : Route) (o : Square) (z : ℝ) : Prop :=
  ∃ i a t, D.frame.Fits t i ∧ |t| ≤ 1157/1000 ∧ Incoming o a t ∧ alive D T i k=true ∧
    tick (price D T i k)+phase R (-t) ≤ a-z

structure View (D T : Ledger) (p : Point) (o : Square) (z : ℝ) : Prop where
  front : Line D T (left p) o z
  back : Line D T (right p) (mirror o) (-z+tick 16480)

theorem Line.weaken (h : Line D T k o w) (hb : π ≤ z+w+tick 167840) :
    Line D T k o (-z+tick 16480) := by
  obtain ⟨i,a,t,hi,ht,he,hl,hc⟩ := h
  refine ⟨i,a,t,hi,ht,he,hl,?_⟩
  norm_num [tick,turnUnit] at hb ⊢
  norm_num [tick,turnUnit] at hc
  linarith only [hb,hc]

theorem line (hd : D.verify=true) (hb : π ≤ z+w+tick 167840)
    (hi : D.frame.Fits r i) (ht : |r| ≤ 1157/1000) (he : Incoming o a r)
    (hs : k=.reverse → r ≤ 0)
    (hl : tick (price D T i k)+phase R (-r) ≤ a-z)
    (hr : tick (opposite D T i k)+phase R r ≤ π-a-w) :
    Line D T k o z := by
  refine ⟨i,a,r,hi,ht,he,?_,hl⟩
  obtain ⟨h₁,_,h₂⟩ := facts hd ht hi
  rw [alive,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · cases k
    · rfl
    · rfl
    · rfl
    · have h₃ := h₁.trans (hs rfl)
      simp only [testSign,decide_eq_true_eq]
      apply Int.cast_nonpos (R:=ℝ) |>.mp
      unfold level at h₃
      linarith only [h₃]
  · apply (Int.cast_le (R:=ℝ)).mp
    apply (mul_le_mul_iff_left₀ turnUnit_pos).mp
    unfold tick at *
    push_cast at *
    linarith only [hl,hr,hb,h₂]

theorem middle (hd : D.verify=true) (hc : D.Cleared D.depth 1 1)
    (hv : valid D T=true) (hx : T.Cleared T.depth 1 1)
    (h : Band t q 6)
    (ht : Lead (Ledger.price D.terms) t z) (hq : Lead (Ledger.price D.terms) (mirror q) w)
    (sum : π ≤ t.θ+z+((mirror q).θ+w)+tick 167840)
    (he : Divider (h.site 2) (h.site 3) a r) (hs : sign s r) :
    Line D T (.first s) (h.site 4) (t.θ+z) ∧
    Line D T (.last s) (mirror (h.site 4)) ((mirror q).θ+w) := by
  constructor
  · obtain ⟨c,u,h₀⟩ := h.split_line 3 4 (by decide)
    obtain ⟨j,hi⟩ := cover hd h₀.height
    have h₁ := Rim.four hd hc hv hx h ht hq sum he hs h₀.exit h₀.height hi
    have h₂ : Outgoing (h.reflect.site 1) (π-c) (-u) := h₀.enter.mirror
    have h₃ := Ledger.two hd hc h.reflect hq h₂ (by rw [abs_neg]; exact h₀.height) hi.flip
    refine line hd sum hi h₀.height h₀.enter (by simp) h₁ ?_
    simp only [opposite,ArchRates,neg_neg] at h₃ ⊢
    linarith only [h₃]
  · obtain ⟨c,u,h₀⟩ := h.split_line 4 5 (by decide)
    obtain ⟨j,hi⟩ := cover hd h₀.height
    have h₁ := five hd hc hv hx h ht hq sum he hs h₀.exit h₀.height hi
    have h₂ : Outgoing (h.reflect.site 0) (π-c) (-u) := h₀.enter.mirror
    have h₃ := Ledger.one hd hc h.reflect hq h₂ (by rw [abs_neg]; exact h₀.height) hi.flip
    refine line hd (by rw [add_comm ((mirror q).θ+w)]; exact sum) hi.flip
      (by rw [abs_neg]; exact h₀.height) h₀.exit.mirror (by simp) ?_ ?_
    · simp only [price,ArchRates,neg_neg] at h₃ ⊢
      linarith only [h₃]
    · rw [opposite,Panel.rev_rev hi.1]
      linarith only [h₁]

theorem visible (hd : D.verify=true) (hc : D.Cleared D.depth 1 1)
    (hv : valid D T=true) (hx : T.Cleared T.depth 1 1)
    (h : Band t q 6)
    (ht : Lead (Ledger.price D.terms) t z) (hq : Lead (Ledger.price D.terms) (mirror q) w)
    (sum : π ≤ t.θ+z+((mirror q).θ+w)+tick 167840)
    (he : Divider (h.site 2) (h.site 3) a r) (hs : 0 ≤ r) :
    View D T .six (h.site 4) (t.θ+z) ∧ View D T .three (h.site 1) (t.θ+z) ∧
    View D T .four (h.site 2) (t.θ+z) := by
  have h₂ : Divider (h.reflect.site 2) (h.reflect.site 3) (π-a) (-r) :=
    ⟨he.enter.mirror.support,he.exit.mirror.support,by rw [abs_neg]; exact he.height,
      he.exit.mirror.lift,he.enter.mirror.lift⟩
  have hm (x : Square) : mirror (mirror x)=x := by simp only [mirror,neg_neg]
  have h₁ : Lead (Ledger.price D.terms) (mirror (mirror t)) z := by
    rw [hm]; exact ht
  have hr : π ≤ (mirror q).θ+w+((mirror (mirror t)).θ+z)+tick 167840 := by
    rw [hm]
    linarith only [sum]
  obtain ⟨e,f⟩ := middle (s:=true) hd hc hv hx h ht hq sum he hs
  obtain ⟨g,k⟩ := middle (s:=false) hd hc hv hx h.reflect hq h₁ hr h₂ (neg_nonpos.mpr hs)
  change Line D T (.last false) (mirror (mirror (h.site 1))) ((mirror (mirror t)).θ+z) at k
  rw [hm,hm] at k
  refine ⟨⟨e,f.weaken sum⟩,⟨k,g.weaken sum⟩,?_,?_⟩
  · obtain ⟨c,u,h₀⟩ := h.split_line 1 2 (by decide)
    obtain ⟨j,hi⟩ := cover hd h₀.height
    have p := Ledger.two hd hc h ht h₀.exit h₀.height hi
    have q₀ : Outgoing (h.reflect.site 3) (π-c) (-u) := h₀.enter.mirror
    have v := Rim.four (s:=false) hd hc hv hx h.reflect hq h₁ hr h₂ (neg_nonpos.mpr hs)
      q₀ (by rw [abs_neg]; exact h₀.height) hi.flip
    refine line (k:=.forward) hd sum hi h₀.height h₀.enter (by simp) ?_ ?_
    · simp only [price,ArchRates] at p ⊢
      linarith only [p]
    · simpa only [opposite,neg_neg] using v
  · apply Line.weaken (w:=(mirror q).θ+w) _ sum
    obtain ⟨j,hi⟩ := cover hd he.height
    have p := Ledger.three hd hc h ht he.exit he.height hi
    have q₀ : Outgoing (h.reflect.site 2) (π-a) (-r) := he.enter.mirror
    have v := Ledger.three hd hc h.reflect hq q₀ (by rw [abs_neg]; exact he.height) hi.flip
    refine line (k:=.reverse) hd (by rw [add_comm ((mirror q).θ+w)]; exact sum)
      hi.flip (by rw [abs_neg]; exact he.height) he.exit.mirror (fun _ => neg_nonpos.mpr hs) ?_ ?_
    · simp only [price,ArchRates,neg_neg] at v ⊢
      linarith only [v]
    · rw [opposite,Panel.rev_rev hi.1]
      simp only [ArchRates] at p
      linarith only [p]

end
end ElevenPilot.Pressure.Rim.Track
