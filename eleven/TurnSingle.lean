module
public import PressureTree
@[expose] public section

/-!
# Dual angular costs along one six-square band

A three-step profile is attached to each direction at the separator
between the third and fourth outer squares. Its two costs are evaluated
at opposite heights. In particular the height bin is shared.
-/
namespace ElevenPilot.Pressure.Ledger
open Real Twelve StarterPanel
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

def checkThird (D : Ledger) (target : ℤ) (i : ℕ) : Bool :=
  let v := D.leaf i
  let u := D.leaf (D.frame.rev i)
  let h := D.hint i
  decide (target ≤ v.g+u.g+(h.plus+h.minus))

def third (D : Ledger) (target : ℤ) : Ledger :=
  { D with
    terms := { D.terms with target := target }
    get := fun i => {D.get i with h := (D.get i).g}}

noncomputable section
variable {D : Ledger} {i : ℕ} {t q : Square} {z w a r : ℝ} {target : ℤ}

theorem third_ok (h : D.checkLeaf i = true) (hc : D.checkThird target i = true) :
    (D.third target).checkLeaf i = true := by
  rw [checkLeaf] at h ⊢
  dsimp only at h ⊢
  rw [Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  simp only [checkThird,decide_eq_true_eq] at hc
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,hc⟩

theorem common {r : ℝ} (hv : D.verify = true) (hr : |r| ≤ 1157/1000)
    (hi : D.frame.Fits r i) (h : D.checkThird target i = true) :
    tick target ≤ (ArchRates (D.leaf i) r).three+
      (ArchRates (D.leaf (D.frame.rev i)) (-r)).three := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true] at hv
  exact (leaf_sound (third_ok (each_sound hv.1.2 i hi.1) h) hr hi).2

variable (hv : D.verify = true) (hc : D.Cleared D.depth 1 1)

theorem active (hr : |r| ≤ 1157/1000) (hi : D.frame.Fits r i) :
    (scheme hv hc).active r (ArchRates (D.leaf i) r) := by
  have h := hv
  rw [verify,Bool.and_eq_true,Bool.and_eq_true] at h
  exact ⟨i,hi.1,(leaf_sound (each_sound h.1.2 i hi.1) hr hi).1⟩

include hv hc in
theorem one (h : Band t q 6) (ht : Lead (price D.terms) t z)
    (he : Outgoing (h.site 0) a r) (hr : |r| ≤ 1157/1000) (hi : D.frame.Fits r i) :
    t.θ + z + (ArchRates (D.leaf i) r).one ≤ a := by
  obtain ⟨b,s,ini⟩ := starter h.left (h.norm 0) (h.outer 0) (h.before 0)
  have st := ht (h.norm 0) (h.outer 0) (h.far 0) ini (h.range 0).1
  let S := scheme hv hc
  obtain ⟨m,_,hm,_⟩ := S.cover s (abs_le.mpr ⟨by linarith only [ini.near],ini.far⟩)
  have h₁ := S.step (h.norm 0) (h.outer 0) (h.far 0) ini.enter he hm (active hv hc hr hi)
  linarith only [st,h₁.first ini.near]

include hv hc in
theorem two (h : Band t q 6) (ht : Lead (price D.terms) t z)
    (he : Outgoing (h.site 1) a r) (hr : |r| ≤ 1157/1000) (hi : D.frame.Fits r i) :
    t.θ + z + (ArchRates (D.leaf i) r).two ≤ a := by
  obtain ⟨b,s,div⟩ := h.split_line 0 1 (by decide)
  have v := hv
  rw [verify,Bool.and_eq_true,Bool.and_eq_true] at v
  obtain ⟨j,hj⟩ := Panel.cover v.1.1 div.height
  have h₀ := one hv hc h ht div.exit div.height hj
  have h₁ := (scheme hv hc).step (h.norm 1) (h.outer 1) (h.far 1)
    div.enter he (active hv hc div.height hj) (active hv hc hr hi)
  linarith only [h₀,h₁.second]

include hv hc in
theorem three (h : Band t q 6) (ht : Lead (price D.terms) t z)
    (he : Outgoing (h.site 2) a r) (hr : |r| ≤ 1157/1000) (hi : D.frame.Fits r i) :
    t.θ + z + (ArchRates (D.leaf i) r).three ≤ a :=
  (scheme hv hc).corner h ht he (active hv hc hr hi)

include hv hc in
theorem through (h : Band t (jump q 1) 6)
    (ht : Lead (price D.terms) t z) (hq : Lead (price D.terms) (mirror (jump q 1)) w)
    (he : Divider (h.site 2) (h.site 3) a r) :
    ∃ i, D.frame.Fits r i ∧
      t.θ+z+(ArchRates (D.leaf i) r).three ≤ a ∧
      -q.θ-2*π+w+(ArchRates (D.leaf (D.frame.rev i)) (-r)).three ≤ π-a := by
  have v := hv
  rw [verify,Bool.and_eq_true,Bool.and_eq_true] at v
  obtain ⟨i,hi⟩ := Panel.cover v.1.1 he.height
  refine ⟨i,hi,three hv hc h ht he.exit he.height hi,?_⟩
  have out : Outgoing (h.reflect.site 2) (π-a) (-r) := he.enter.mirror
  have h₂ := three hv hc h.reflect hq out (by rw [abs_neg]; exact he.height) hi.flip
  simp only [mirror,jump,Int.cast_one,one_mul] at h₂
  linarith only [h₂]

include hv hc in
theorem sum_bound (hd : each D.n (D.checkThird target) = true)
    (h : Band t (jump q 1) 6)
    (ht : Lead (price D.terms) t z) (hq : Lead (price D.terms) (mirror (jump q 1)) w) :
    t.θ-q.θ+z+w+tick target ≤ 3*π := by
  obtain ⟨a,r,e⟩ := h.split_line 2 3 (by decide)
  obtain ⟨i,hi,p,s⟩ := through hv hc h ht hq e
  have hh := common hv e.height hi (each_sound hd i hi.1)
  linarith only [p,s,hh]

end
end ElevenPilot.Pressure.Ledger
