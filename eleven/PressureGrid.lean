module
public import PressureTangent
@[expose] public section

/-! ## Height certificates indexed by a complete binary tree -/
namespace ElevenPilot.Pressure
open Real Twelve StarterPanel
set_option maxHeartbeats 1800000

structure Terms where
  slope : ℤ
  other : ℤ
  bump : ℤ
  target : ℤ

structure Hint where
  slope : ℕ
  other : ℕ
  plus : ℤ
  minus : ℤ

structure Ledger where
  depth : ℕ
  terms : Terms
  get : ℕ → Arch
  hint : ℕ → Hint

namespace Ledger

def n (D : Ledger) := 2^D.depth
def frame (D : Ledger) : Panel := ⟨D.n,fun i => (D.get (D.n+i)).lo,fun _ => 0⟩
def leaf (D : Ledger) (i : ℕ) := D.get (D.n+i)

def fees (p : Terms) (v : Arch) (h : Hint) : Bool :=
  decide (50000000 ≤ v.neg) ||
  (tangent p.slope v.a v.lo v.neg h.slope &&
   tangent p.other (v.a+p.bump) v.lo v.neg h.other)

def checkLeaf (D : Ledger) (i : ℕ) : Bool :=
  let v := D.leaf i
  let u := D.leaf (D.frame.rev i)
  let z := max 0 (max v.lo v.neg)
  let h := D.hint i
  let j := h.plus+h.minus
  fees D.terms v h &&
  Rebate.down z h.plus && Rebate.down (-z) h.minus &&
  decide (v.neg = u.lo ∧ v.b ≤ v.e+j ∧ v.c ≤ v.f+j ∧ 2*v.d ≤ v.e+v.g+2*j ∧
    D.terms.target ≤ v.h+u.h+j)

def checkTree (D : Ledger) (i : ℕ) : Bool :=
  let v := D.get i
  v.check && (decide (D.n ≤ i) ||
    (v.wrap (D.get (2*i)) && v.wrap (D.get (2*i+1))))

def verify (D : Ledger) : Bool :=
  D.frame.coherent &&
  each D.n D.checkLeaf &&
  each (2*D.n-1) (fun i => D.checkTree (i+1))

noncomputable section

def price (p : Terms) (t : ℝ) := max (tick p.slope*t) (tick p.other*t+tick p.bump)

def ArchRates (v : Arch) (t : ℝ) : Rates :=
  ⟨tick v.e+phase R (-t),tick v.f+phase R (-t),tick v.g+phase R (-t),tick v.h+phase R (-t)⟩

variable {p : Terms} {v u : Arch} {h : Hint} {t : ℝ} {D : Ledger} {i : ℕ}

theorem fees_sound (hp : fees p v h = true) (hl : level v.lo ≤ t) (hw : level v.neg ≤ -t)
    (ht : |t| ≤ 1157/1000) (h₀ : -1/2 < t) :
    tick v.a ≤ -price p t + phase R t := by
  simp only [fees,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at hp
  rcases hp with hh|⟨hh,hk⟩
  · have h₁ : (50000000:ℝ) ≤ v.neg := by exact_mod_cast hh
    unfold level at hw
    linarith only [h₀,hw,h₁]
  have a := tangent_sound hh hl hw h₀ (abs_le.mp ht).2
  have b := tangent_sound hk hl hw h₀ (abs_le.mp ht).2
  rw [show tick (v.a+p.bump)=tick v.a+tick p.bump by simp [tick,add_mul]] at b
  unfold price
  rcases max_choice (tick p.slope*t) (tick p.other*t+tick p.bump) with he|he <;>
    rw [he] <;> linarith only [a,b]

theorem leaf_sound (hs : D.checkLeaf i = true)
    (ht : |t| ≤ 1157/1000) (hf : D.frame.Fits t i) :
    (D.leaf i).Contains (price D.terms) t (ArchRates (D.leaf i) t) ∧
    tick D.terms.target ≤ (ArchRates (D.leaf i) t).four+
      (ArchRates (D.leaf (D.frame.rev i)) (-t)).four := by
  let v := D.leaf i
  let u := D.leaf (D.frame.rev i)
  let h := D.hint i
  let z := max 0 (max v.lo v.neg)
  change (fees D.terms v h && Rebate.down z h.plus && Rebate.down (-z) h.minus &&
    decide (v.neg=u.lo ∧ v.b ≤ v.e+(h.plus+h.minus) ∧ v.c ≤ v.f+(h.plus+h.minus) ∧
      2*v.d ≤ v.e+v.g+2*(h.plus+h.minus) ∧ D.terms.target ≤ v.h+u.h+(h.plus+h.minus))) = true at hs
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hs
  obtain ⟨⟨⟨cp,cu⟩,cd⟩,he,h1,h2,h3,h4⟩ := hs
  have hl : level v.lo ≤ t := hf.2.1
  have hw : level v.neg ≤ -t := by rw [he]; exact hf.2.2
  have fee := fees_sound cp hl hw ht
  have ju : tick h.plus ≤ phase R (level z) := Rebate.down_ok cu
  have jd : tick h.minus ≤ phase R (-level z) := by
    have h₀ := Rebate.down_ok cd
    rwa [Int.cast_neg,neg_div] at h₀
  have hj : tick h.plus+tick h.minus ≤ phase R t+phase R (-t) := by
    apply (add_le_add ju jd).trans
    have hz : level z=max 0 (max (level v.lo) (level v.neg)) := by
      unfold level z
      push_cast
      rw [←max_div_div_right (by positivity),←max_div_div_right (by positivity),zero_div]
    rw [hz]
    exact jointPhase_min (by norm_num [R]) ht hl hw
  have hb := tick_mono h1
  have hc := tick_mono h2
  have hd := tick_mono h3
  have he' := tick_mono h4
  change v.Contains _ _ (ArchRates v t) ∧
    tick D.terms.target ≤ (ArchRates v t).four+(ArchRates u (-t)).four
  refine ⟨⟨hl,hw,fee,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals
    simp only [ArchRates,neg_neg,tick,Int.cast_add,Int.cast_mul,Int.cast_ofNat] at hb hc hd he' hj ⊢
    linarith only [hb,hc,hd,he',hj]

end
end Ledger
end ElevenPilot.Pressure
