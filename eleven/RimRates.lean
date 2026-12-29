module
public import RimLong
@[expose] public section

/-!
# Signed profiles at the two ends of a six-square chain

The three numbers per height interval give the two fifth-step
profiles and the initial price at the opposite end. Every envelope
is rounded outwards, including when the height is negative.
-/
namespace ElevenPilot.Pressure.Rim
open Real Twelve StarterPanel Ledger
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

structure Rates where
  lo : ℤ
  plus : ℤ
  minus : ℤ
  start : ℤ

inductive Side | left (s : Bool) | right

def Rates.get (v : Rates) : Side → ℤ
  | .left s => if s then v.plus else v.minus
  | .right => v.start

def Rates.wraps (x y : Rates) :=
  decide (x.lo ≤ y.lo ∧ x.plus ≤ y.plus ∧ x.minus ≤ y.minus ∧ x.start ≤ y.start)

def Rates.left (x : Rates) (D T : Ledger) (i : ℕ) (s : Bool) :=
  let y := output (T.leaf i) s true
  decide (167840 < y+(D.leaf (D.frame.rev i)).e+joint D i ∨
    -100000000 ≤ x.lo ∧ x.get (.left s) ≤ y+(T.hint i).plus)

def Rates.right (x : Rates) (D : Ledger) (i : ℕ) :=
  let m := (D.leaf i).neg
  decide (50000000 ≤ m ∨
    x.start*100000000 ≤ 100400*m ∧ (x.start+22500)*100000000 ≤ 70400*m)

def Rates.leaf (x : Rates) (D T : Ledger) (i : ℕ) :=
  decide (x.lo ≤ (D.leaf i).lo) &&
  Rebate.down (D.leaf i).neg (T.hint i).plus &&
  x.left D T i true && x.left D T i false && x.right D i

def Rates.slope (x : Rates) (D T : Ledger) (i : ℕ) :=
  let v := D.leaf i
  let u := x.lo+10247050
  let c := if u < 0 then 48700 else 48690
  decide (167840 < output (T.leaf i) true true+(D.leaf (D.frame.rev i)).e+joint D i ∨
    -40000000 ≤ x.lo ∧ -27000000 ≤ v.neg ∧
    175980*100000000 ≤ x.plus*100000000+c*u)

structure ArrayRates where
  atNode : ℕ → Rates

def ArrayRates.leaf (A : ArrayRates) (D : Ledger) (i : ℕ) := A.atNode (D.n+i)

def ArrayRates.nested (A : ArrayRates) (D : Ledger) :=
  each (D.n-1) (fun i =>
    let k := i+1
    (A.atNode k).wraps (A.atNode (2*k)) && (A.atNode k).wraps (A.atNode (2*k+1)))

def ArrayRates.valid (A : ArrayRates) (D T : Ledger) :=
  decide (D.terms.slope = 100400 ∧ D.terms.other = 70400 ∧ D.terms.bump = 22500) &&
  each D.n (fun i => (A.leaf D i).leaf D T i && (A.leaf D i).slope D T i) &&
  A.nested D

theorem ArrayRates.nested_of_valid {A : ArrayRates} {D T : Ledger} (ha : A.valid D T=true) :
    A.nested D=true := (Bool.and_eq_true_iff.mp ha).2

noncomputable section
variable {D T : Ledger} {A : ArrayRates} {i j d : ℕ} {s : Bool} {t w a b z : ℝ} {side : Side}

structure Fits (v : Rates) (side : Side) (t r : ℝ) : Prop where
  lower : level v.lo ≤ t
  cost : tick (v.get side) ≤ r

theorem Fits.raise {v u : Rates} (h : Fits v side t w) (hc : u.wraps v = true) :
    Fits u side t w := by
  rw [Rates.wraps,decide_eq_true_eq] at hc
  refine ⟨(level_mono hc.1).trans h.lower,(tick_mono ?_).trans h.cost⟩
  cases side with
  | left b => cases b; exact hc.2.2.1; exact hc.2.1
  | right => exact hc.2.2.2

theorem pass (ha : A.nested D=true) (hi : 0 < i) (hd : Descend d i j)
    (hj : j < 2*D.n) (h : Fits (A.atNode j) side t w) :
    i ≤ j ∧ Fits (A.atNode i) side t w := by
  unfold ArrayRates.nested at ha
  have both (k : ℕ) (hk : 0 < k) (hk' : k < D.n) :
      (A.atNode k).wraps (A.atNode (2*k)) = true ∧
      (A.atNode k).wraps (A.atNode (2*k+1)) = true := by
    have he := each_sound ha (k-1) (by omega)
    simpa only [Nat.sub_add_cancel hk,Bool.and_eq_true] using he
  induction d generalizing i with
  | zero => rw [Descend] at hd; exact hd.symm ▸ And.intro le_rfl h
  | succ d ih =>
    rw [Descend] at hd
    rcases hd with hd|hd
    · obtain ⟨e,f⟩ := ih (by omega : 0 < 2*i) hd
      exact ⟨by omega,f.raise (both i hi (by omega)).1⟩
    · obtain ⟨e,f⟩ := ih (by omega : 0 < 2*i+1) hd
      exact ⟨by omega,f.raise (both i hi (by omega)).2⟩

theorem leaf_valid (ha : A.valid D T=true) (hi : i < D.n) :
    (A.leaf D i).leaf D T i=true ∧ (A.leaf D i).slope D T i=true := by
  rw [ArrayRates.valid,Bool.and_eq_true,Bool.and_eq_true] at ha
  exact Bool.and_eq_true_iff.mp (each_sound ha.1.2 i hi)

theorem forward (ha : A.valid D T=true) (hd : D.verify=true)
    (hi : D.frame.Fits t i) (ht : |t| ≤ 1157/1000) (hs : active D T i s)
    (hc : tick (output (T.leaf i) s true)+phase R (-t) ≤ z) :
    Fits (A.leaf D i) (.left s) t z ∧ -1 ≤ t := by
  obtain ⟨hl,hn,_⟩ := facts hd ht hi
  have h := (leaf_valid ha hi.1).1
  simp only [Rates.leaf,Bool.and_eq_true,decide_eq_true_eq] at h
  have h₁ := (level_mono h.1.1.1.1).trans hl
  have e : (A.leaf D i).left D T i s=true := by cases s; exact h.1.2; exact h.1.1.2
  simp only [Rates.left,decide_eq_true_eq] at e
  obtain ⟨hx,hy⟩ := e.resolve_left (not_lt.mpr hs)
  have hm := (Rebate.down_ok h.1.1.1.2).trans (phase_le (by norm_num [R]) hn)
  refine ⟨⟨h₁,(tick_mono hy).trans ?_⟩,?_⟩
  · rw [show ∀ i j, tick (i+j)=tick i+tick j by intros; simp [tick,add_mul]]
    exact (add_le_add le_rfl hm).trans hc
  · have hv := (level_mono hx).trans h₁
    norm_num [level] at hv
    exact hv

theorem backward (ha : A.valid D T=true) (hd : D.verify=true)
    (hi : D.frame.Fits t i) (hl : -1/2<t) (hu : t ≤ 1157/1000)
    (hc : -price D.terms t ≤ z) :
    Fits (A.leaf D i) .right t z := by
  have ht : |t| ≤ 1157/1000 := abs_le.mpr ⟨by linarith,hu⟩
  obtain ⟨hlow,hn,_⟩ := facts hd ht hi
  have h := (leaf_valid ha hi.1).1
  simp only [Rates.leaf,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨(level_mono h.1.1.1.1).trans hlow,le_trans ?_ hc⟩
  rw [ArrayRates.valid,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ha
  have hr := h.2
  simp only [Rates.right,decide_eq_true_eq] at hr
  have hm := mul_le_mul_of_nonneg_right hn turnUnit_pos.le
  unfold level at hm
  rcases hr with hr|⟨h₁,h₂⟩
  · have he := (level_mono hr).trans hn
    norm_num [level] at he
    linarith only [he,hl]
  have x := mul_le_mul_of_nonneg_right (Int.cast_le (R:=ℝ) |>.mpr h₁) turnUnit_pos.le
  have y := mul_le_mul_of_nonneg_right (Int.cast_le (R:=ℝ) |>.mpr h₂) turnUnit_pos.le
  push_cast at x y
  simp only [Rates.get,price,ha.1.1.1,ha.1.1.2.1,ha.1.1.2.2]
  rw [le_neg, max_le_iff]
  unfold tick
  push_cast
  constructor <;> linarith only [hm,x,y]

end
end ElevenPilot.Pressure.Rim
