module
public import BadgeFace
public import PressureCenter
public import TurnSingle
@[expose] public section

/-! ## The opening across two outer squares

Opposite signed heights describe the same dividing line. Here the
first, rather than the fourth, rates are added on that line.
-/
namespace ElevenPilot.Badge
open Real Twelve Pressure Pressure.Ledger StarterPanel
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

def sumCheck (D : Ledger) (target : ℤ) (i : ℕ) : Bool :=
  let v := D.leaf i
  let u := D.leaf (D.frame.rev i)
  let h := D.hint i
  decide (target ≤ v.e+u.e+(h.plus+h.minus))

def first (D : Ledger) (target : ℤ) : Ledger :=
  ⟨D.depth,{D.terms with target := target},(fun i => {D.get i with h := (D.get i).e}),D.hint⟩

noncomputable section
variable {D : Ledger} {i : ℕ} {t u q : Square} {r z w : ℝ} {target : ℤ} {b c : Bool}

private theorem first_ok (h : D.checkLeaf i = true) (hc : sumCheck D target i = true) :
    (first D target).checkLeaf i = true := by
  rw [checkLeaf] at h ⊢
  dsimp only at h ⊢
  rw [Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  simp only [sumCheck,decide_eq_true_eq] at hc
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,hc⟩

theorem first_sum (hv : D.verify = true) (hr : |r| ≤ 1157/1000)
    (hi : D.frame.Fits r i) (h : sumCheck D target i = true) :
    tick target ≤ (ArchRates (D.leaf i) r).one+
      (ArchRates (D.leaf (D.frame.rev i)) (-r)).one := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true] at hv
  exact (leaf_sound (first_ok (each_sound hv.1.2 i hi.1) h) hr hi).2

theorem lower_gap (hv : D.verify = true) (hc : D.Cleared D.depth 1 1)
    (hd : each D.n (sumCheck D target) = true) (h : Band t u 2)
    (ht : Lead (price D.terms) t z) (hu : Lead (price D.terms) (mirror u) w) :
    t.θ-u.θ+z+w+tick target ≤ π := by
  obtain ⟨a,r,e⟩ := h.split_line 0 1 (by decide)
  have v := hv
  rw [verify,Bool.and_eq_true,Bool.and_eq_true] at v
  obtain ⟨i,hi⟩ := Panel.cover v.1.1 e.height
  have lhs := (scheme hv hc).entry h.left ht (h.norm 0) (h.outer 0) (h.far 0) (h.before 0)
    (h.range 0).1 e.exit (active hv hc e.height hi)
  have he : Outgoing (h.reflect.site 0) (π-a) (-r) := e.enter.mirror
  have rhs := (scheme hv hc).entry h.reflect.left hu (h.reflect.norm 0) (h.reflect.outer 0)
    (h.reflect.far 0) (h.reflect.before 0) (h.reflect.range 0).1 he
    (active hv hc (by rw [abs_neg]; exact e.height) hi.flip)
  simp only [mirror] at rhs
  linarith only [lhs,rhs,first_sum hv e.height hi (each_sound hd i hi.1)]

theorem axis_flip (b : Bool) : axis b + axis (!b) = π/2 := by
  cases b <;> simp [axis]

set_option maxHeartbeats 400000000 in
theorem checked : each Pressure224.table.n (sumCheck Pressure224.table (-11931)) = true := by
  decide +kernel

theorem opening (h : Band t u 2)
    (ht : Tight (face (mirror t) b)) (hu : Tight (face u (!c))) :
    rate*((face (mirror t) b).a+(face u (!c)).a-1)+77/1000 ≤
      u.θ-t.θ+axis (!b)+axis c-π := by
  have hx := lower_gap Pressure224.checked Pressure224.cleared checked h
    (ht.lead_forward 167940) (hu.lead 167940)
  have h₀ : π+77/1000 ≤ 2*rate + tick (-11931) := by
    unfold rate tick turnUnit
    push_cast
    linarith only [pi_gt_d20]
  linarith only [hx,h₀,axis_flip b,axis_flip c]

end
end ElevenPilot.Badge
