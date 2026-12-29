module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
The whole continuous family in Theorem 1.1 is realizable.  This module
proves the construction direction only.  Arbitrary center and angle data
are allowed in the statement of feasibility.
-/
namespace Ten
open Real
noncomputable section

abbrev P := ℝ × ℝ

def frame (c : P) (θ : ℝ) (z : P) : P :=
  ((z.1 - c.1) * cos θ + (z.2 - c.2) * sin θ,
   (z.2 - c.2) * cos θ - (z.1 - c.1) * sin θ)

def closed (c : P) (θ : ℝ) (z : P) : Prop :=
  |(frame c θ z).1| ≤ 1/2 ∧ |(frame c θ z).2| ≤ 1/2

def inside (c : P) (θ : ℝ) (z : P) : Prop :=
  |(frame c θ z).1| < 1/2 ∧ |(frame c θ z).2| < 1/2

def Packing (c : Fin 10 → P) (θ : Fin 10 → ℝ) (R : ℝ) : Prop :=
  0 ≤ R ∧
  (∀ i z, closed (c i) (θ i) z → z.1^2 + z.2^2 ≤ R^2) ∧
  ∀ i j, i ≠ j → ∀ z, inside (c i) (θ i) z → ¬ inside (c j) (θ j) z

def L : ℝ := (√17 - 1)/2
def Rstar : ℝ := 3/√2

lemma facts : 3/2 ≤ L ∧ L < 8/5 ∧ L^2 + L = 4 ∧ Rstar^2 = 9/2 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17)
  have h' := Real.sqrt_nonneg (17:ℝ)
  unfold L Rstar
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num

def centers (a b t u v w : ℝ) (i : Fin 10) : P :=
  match i.val with
  | 0 => (-1, 1)
  | 1 => (0, a)
  | 2 => (1, 1)
  | 3 => (t, 0)
  | 4 => (u, 0)
  | 5 => (v, 0)
  | 6 => (w, 0)
  | 7 => (-1, -1)
  | 8 => (0, -b)
  | _ => (1, -1)

private def safe (p : P) : Prop :=
  (|p.1| ≤ 1 ∧ |p.2| ≤ 1) ∨
  (|p.1| ≤ L ∧ p.2 = 0) ∨ (p.1 = 0 ∧ |p.2| ≤ L)

private lemma contained (p : P) (h : safe p) (z : P) (hz : closed p 0 z) :
    z.1^2 + z.2^2 ≤ Rstar^2 := by
  simp only [closed, frame, cos_zero, sin_zero, mul_one, mul_zero, add_zero, sub_zero] at hz
  have bnd (x y : ℝ) (hh : |x-y| ≤ 1/2) : |x| ≤ |y| + 1/2 := by
    have t := abs_add_le (x-y) y
    rw [sub_add_cancel] at t
    linarith
  have h1 := bnd _ _ hz.1
  have h2 := bnd _ _ hz.2
  have step (x r : ℝ) (hx : |x| ≤ r) : x^2 ≤ r^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [facts.2.2.2]
  rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩ | ⟨hx,hy⟩
  · linarith [step z.1 (3/2) (by linarith), step z.2 (3/2) (by linarith)]
  · rw [hy, abs_zero] at h2
    linarith [step z.1 (L+1/2) (by linarith),step z.2 (1/2) (by linarith),facts.2.2.1]
  · rw [hx, abs_zero] at h1
    linarith [step z.2 (L+1/2) (by linarith),step z.1 (1/2) (by linarith),facts.2.2.1]

private def sep (p q : P) : Prop :=
  p.1 + 1 ≤ q.1 ∨ q.1 + 1 ≤ p.1 ∨ p.2 + 1 ≤ q.2 ∨ q.2 + 1 ≤ p.2

private lemma apart (p q : P) (h : sep p q) (z : P)
    (hp : inside p 0 z) (hq : inside q 0 z) : False := by
  simp only [inside, frame, cos_zero, sin_zero, mul_one, mul_zero, add_zero, sub_zero,
    abs_lt] at hp hq
  rcases h with h|h|h|h <;> linarith

set_option maxHeartbeats 8000000 in
theorem family (a b t u v w : ℝ)
    (ha : 1 ≤ a) (ha' : a ≤ L) (hb : 1 ≤ b) (hb' : b ≤ L)
    (ht : -L ≤ t) (htu : t+1 ≤ u) (huv : u+1 ≤ v)
    (hvw : v+1 ≤ w) (hw : w ≤ L) :
    Packing (centers a b t u v w) (fun _ => 0) Rstar := by
  have hL := facts.1
  refine ⟨by unfold Rstar; positivity, ?_, ?_⟩
  · intro i z hz
    apply contained _ _ z hz
    have at0 : |t| ≤ L := abs_le.mpr ⟨ht, by linarith⟩
    have au0 : |u| ≤ L := abs_le.mpr ⟨by linarith, by linarith⟩
    have av0 : |v| ≤ L := abs_le.mpr ⟨by linarith, by linarith⟩
    have aw0 : |w| ≤ L := abs_le.mpr ⟨by linarith, hw⟩
    have aa0 : |a| ≤ L := abs_le.mpr ⟨by linarith, ha'⟩
    have ab0 : |b| ≤ L := abs_le.mpr ⟨by linarith, hb'⟩
    fin_cases i <;> norm_num [centers, safe, at0,au0,av0,aw0,aa0,ab0]
  · intro i j hij z h1 h2
    apply apart _ _ _ z h1 h2
    have htv : t+1 ≤ v := by linarith
    have htw : t+1 ≤ w := by linarith
    have huw : u+1 ≤ w := by linarith
    have hbm : -b + 1 ≤ 0 := by linarith
    have hab : -b + 1 ≤ a := by linarith
    fin_cases i <;> fin_cases j <;> first
      | exact (hij rfl).elim
      | norm_num [centers,sep,htu,huv,hvw,htv,htw,huw,ha,hb,hbm,hab]

theorem example_packing : ∃ (c : Fin 10 → P) (θ : Fin 10 → ℝ), Packing c θ Rstar := by
  have hL := facts.1
  exact ⟨_,_, family 1 1 (-3/2) (-1/2) (1/2) (3/2) (by norm_num)
    (by linarith) (by norm_num) (by linarith) (by linarith) (by norm_num)
    (by norm_num) (by norm_num) hL⟩

end
end Ten
