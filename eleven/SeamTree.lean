module
public import TurnSingle
@[expose] public section

/-! # Price profiles at a prescribed square of a six-square band

The profiles are independent of the two end squares.  Left and right
heights are both directed *into* the prescribed square.  The left
profile includes the condition that the two ends can reach the same
separator.  We keep a tree of rectangular lower enclosures of the
profiles so that several different geometry tests can reuse it.
-/
namespace ElevenPilot.Pressure.Seam
open Real Twelve StarterPanel Ledger
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

structure Rung where
  lo : ℤ
  neg : ℤ
  left : ℤ
  right : ℤ

structure Atlas where
  get : ℕ → Rung
  correction : ℕ → ℤ

def Rung.relax (x y : Rung) : Bool :=
  decide (x.lo ≤ y.lo ∧ x.neg ≤ y.neg ∧ x.left ≤ y.left ∧ x.right ≤ y.right)

def Atlas.check (A : Atlas) (D : Ledger) (i : ℕ) : Bool :=
  let s := A.get (D.n+i)
  let v := D.leaf i
  let w := A.correction i
  Rebate.down v.neg w &&
  decide (s.lo ≤ v.lo ∧ s.neg ≤ v.neg ∧ s.right ≤ v.f+w) &&
  (decide (s.left ≤ v.g+w) || D.checkThird 167841 i)

def Atlas.verify (A : Atlas) (D : Ledger) : Bool :=
  each D.n (A.check D) && each (D.n-1) (fun i =>
    (A.get (i+1)).relax (A.get (2*(i+1))) &&
    (A.get (i+1)).relax (A.get (2*(i+1)+1)))

noncomputable section

def Rung.Fits (x : Rung) (t r : ℝ) (b : Bool) : Prop :=
  level x.lo ≤ t ∧ level x.neg ≤ -t ∧ tick (if b then x.left else x.right) ≤ r

variable {x y : Rung} {t r : ℝ} {b : Bool} {i j d : ℕ} {D : Ledger} {A : Atlas}

theorem Rung.pass (h : x.relax y = true) (hy : y.Fits t r b) : x.Fits t r b := by
  simp only [relax,decide_eq_true_eq] at h
  have hc : (if b then x.left else x.right) ≤ (if b then y.left else y.right) := by
    split
    · exact h.2.2.1
    · exact h.2.2.2
  exact ⟨(level_mono h.1).trans hy.1,(level_mono h.2.1).trans hy.2.1,
    (tick_mono hc).trans hy.2.2⟩

theorem Atlas.pass (ha : A.verify D = true) (hi : 0 < i) (hd : Descend d i j)
    (hj : j < 2*D.n) (h : (A.get j).Fits t r b) :
    i ≤ j ∧ (A.get i).Fits t r b := by
  rw [verify,Bool.and_eq_true] at ha
  have step (k : ℕ) (hk : 0 < k) (hk' : k < D.n) :
      (A.get k).relax (A.get (2*k)) = true ∧
      (A.get k).relax (A.get (2*k+1)) = true := by
    have c := each_sound ha.2 (k-1) (by omega)
    simpa only [Nat.sub_add_cancel hk,Bool.and_eq_true] using c
  induction d generalizing i with
  | zero =>
    rw [Descend] at hd
    exact hd.symm ▸ And.intro le_rfl h
  | succ d ih =>
    rw [Descend] at hd
    rcases hd with a|a
    · obtain ⟨hl,hc⟩ := ih (by omega : 0 < 2*i) a
      exact ⟨by omega,Rung.pass (step i hi (by omega)).1 hc⟩
    · obtain ⟨hl,hc⟩ := ih (by omega : 0 < 2*i+1) a
      exact ⟨by omega,Rung.pass (step i hi (by omega)).2 hc⟩

theorem Atlas.leaf (ha : A.verify D = true) (hv : D.verify = true)
    (ht : |t| ≤ 1157/1000) (hi : D.frame.Fits t i) :
    (A.get (D.n+i)).Fits t (ArchRates (D.leaf i) t).two false ∧
    ((ArchRates (D.leaf i) t).three+(ArchRates (D.leaf (D.frame.rev i)) (-t)).three
      ≤ tick 167840 → (A.get (D.n+i)).Fits t (ArchRates (D.leaf i) t).three true) := by
  rw [verify,Bool.and_eq_true] at ha
  have h := each_sound ha.1 i hi.1
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨hc,hl,hn,hr⟩,he⟩
  have heq : (D.leaf i).neg = (D.leaf (D.frame.rev i)).lo := by
    have hh := hv
    rw [Ledger.verify,Bool.and_eq_true,Bool.and_eq_true] at hh
    have h₀ := each_sound hh.1.2 i hi.1
    simp only [checkLeaf,Bool.and_eq_true,decide_eq_true_eq] at h₀
    exact h₀.2.1
  have he' : level (D.leaf i).neg ≤ -t := by rw [heq]; exact hi.2.2
  have hp : tick (A.correction i) ≤ phase R (-t) :=
    (Rebate.down_ok hc).trans (phase_le (by norm_num [R]) he')
  have hlo := (level_mono hl).trans (show level (D.leaf i).lo ≤ t from hi.2.1)
  have hhi := (level_mono hn).trans he'
  refine ⟨⟨hlo,hhi,?_⟩,fun h₁ => ⟨hlo,hhi,?_⟩⟩
  · have hx := tick_mono hr
    simp only [tick,Int.cast_add,add_mul] at hx
    exact hx.trans (add_le_add le_rfl hp)
  · rcases he with he|he
    · have hx := tick_mono he
      simp only [tick,Int.cast_add,add_mul] at hx
      exact hx.trans (add_le_add le_rfl hp)
    · have hb := (Ledger.common hv ht hi he).trans h₁
      norm_num [tick] at hb
      linarith only [turnUnit_pos,hb]

end

def test (x y : Rung) : Bool :=
  decide (0 < x.neg ∨ 0 < y.lo) ||
  checkTurn x.lo y.lo (max (-92160) (167841-x.left-y.right))

def sweep (A : Atlas) : ℕ → ℕ → ℕ → Bool
  | 0, i, j => test (A.get i) (A.get j)
  | d+1, i, j => test (A.get i) (A.get j) ||
    (sweep A d (2*i) (2*j) && sweep A d (2*i) (2*j+1) &&
      sweep A d (2*i+1) (2*j) && sweep A d (2*i+1) (2*j+1))

noncomputable section
variable {D : Ledger} {A : Atlas} {o : Square} {a s t w z : ℝ}
  {i j l r d : ℕ}

theorem sweep_sound (ha : A.verify D = true) (hn : Normalized o) (ho : ¬Inner o)
    (hf : o.far ≤ R^2) (hi : Incoming o a t) (he : Outgoing o s w)
    (ht : 0 ≤ t) (hl : (A.get l).Fits t (a-z) true)
    (hr : (A.get r).Fits (-w) (z+tick 167840-s) false)
    (hl' : l < 2*D.n) (hr' : r < 2*D.n)
    (ci : 0 < i) (cj : 0 < j) (di : Descend d i l) (dj : Descend d j r)
    (h : sweep A d i j = true) : 0 < -w := by
  by_contra! hw
  induction d generalizing i j with
  | _ =>
    have small (hc : test (A.get i) (A.get j) = true) : False := by
      have hx := (Atlas.pass ha ci di hl' hl).2
      have hy := (Atlas.pass ha cj dj hr' hr).2
      simp only [test,Bool.or_eq_true,decide_eq_true_eq] at hc
      rcases hc with (h₁|h₁)|hc
      · have hp : (0:ℝ) < (A.get i).neg := by exact_mod_cast h₁
        have hq := hx.2.1
        unfold level at hq
        linarith only [hq,hp,ht]
      · have hp : (0:ℝ) < (A.get j).lo := by exact_mod_cast h₁
        have hq := hy.1
        unfold level at hq
        linarith only [hq,hp,hw]
      · have turn := TurnBound.apply (checkTurn_sound hc) hn ho hf hi he hx.1 hy.1
        have step := tick_mono (le_max_right (-92160)
          (167841-(A.get i).left-(A.get j).right))
        have left := hx.2.2
        have right := hy.2.2
        norm_num [tick] at turn step left right
        linarith only [turn,step,left,right,turnUnit_pos]
    first
    | rw [sweep] at h
      exact small h
    | simp only [sweep,Bool.or_eq_true,Bool.and_eq_true] at h
      rcases h with hh|⟨⟨⟨a₁,a₂⟩,a₃⟩,a₄⟩
      · exact small hh
      · rw [Descend] at di dj
        rename_i d ih
        rcases di with aa|aa <;> rcases dj with bb|bb
        · exact ih (by omega) (by omega) aa bb a₁
        · exact ih (by omega) (by omega) aa bb a₂
        · exact ih (by omega) (by omega) aa bb a₃
        · exact ih (by omega) (by omega) aa bb a₄

end
end ElevenPilot.Pressure.Seam
