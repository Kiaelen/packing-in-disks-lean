module
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import DiskTwelveCore

@[expose] public section
/-!
# A posteriori proof of roots of quadratic systems

Coordinates are expressed in units of the last place of an integer seed.
A certificate consists of an integer approximate inverse B with denominator M.
It acts on the translated equations c + A x + Q(x) in the unit cube.
All tests below are on integers, including an explicit bound on the
nonlinear remainder. The proof does not presume invertibility of B.
-/
namespace Quadratic
open Finset Metric Function
open scoped NNReal
set_option maxHeartbeats 1200000
abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Fin n → Fin n → ℤ
abbrev Term (n : ℕ) := ℤ × Fin n × Fin n

variable {n : ℕ}

structure System (n : ℕ) where
  c : Fin n → ℤ
  a : Mat n
  q : Fin n → List (Term n)

def total : {n : ℕ} → (Fin n → ℤ) → ℤ
  | 0, _ => 0
  | _+1, f => f 0 + total (fun i => f i.succ)

theorem total_sum (f : Fin n → ℤ) : total f = ∑ i, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,Fin.sum_univ_succ,ih]

def mass : List (Term n) → ℤ
  | [] => 0
  | (a,_,_)::l => |a| + mass l

noncomputable def evalQ (x : Vec n) : List (Term n) → ℝ
  | [] => 0
  | (a,i,j)::l => (a:ℝ)*x i*x j + evalQ x l

noncomputable def linear (a : Mat n) : Vec n →ₗ[ℝ] Vec n where
  toFun x i := ∑ j, (a i j:ℝ)*x j
  map_add' x y := by ext i; simp [mul_add,sum_add_distrib]
  map_smul' r x := by
    ext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun j _ => by ring

theorem linear_apply (a : Mat n) (x : Vec n) (i : Fin n) :
    linear a x i = ∑ j, (a i j:ℝ)*x j := rfl

noncomputable def val (p : System n) (x : Vec n) : Vec n :=
  fun i => (p.c i:ℝ) + linear p.a x i + evalQ x (p.q i)

def residual (p : System n) (b : Mat n) (m : ℤ) (i j : Fin n) : ℤ :=
  (if j=i then m else 0) - total fun k => b i k * p.a k j

def err (p : System n) (b : Mat n) (m : ℤ) (i : Fin n) :=
  total fun j => |residual p b m i j|

def budget (p : System n) (b : Mat n) (i : Fin n) :=
  total fun j => |b i j| * mass (p.q j)

def drift (p : System n) (b : Mat n) (i : Fin n) :=
  |total fun j => b i j * p.c j|

def checkRow (p : System n) (b : Mat n) (m : ℤ) (i : Fin n) : Bool :=
  decide (8 * err p b m i ≤ m ∧ 16 * budget p b i ≤ m ∧ 4 * drift p b i ≤ 3*m)

structure Certified (p : System n) (b : Mat n) (m : ℤ) : Prop where
  pos : 0 < m
  rows : ∀ i, checkRow p b m i = true

noncomputable section
variable {p : System n} {b : Mat n} {m : ℤ}

theorem Certified.bounds (H : Certified p b m) (i : Fin n) :
    (err p b m i:ℝ) ≤ m/8 ∧ (budget p b i:ℝ) ≤ m/16 ∧ (drift p b i:ℝ) ≤ 3*m/4 := by
  have h := H.rows i
  rw [checkRow,decide_eq_true_eq] at h
  rcases h with ⟨a,b',c⟩
  constructor
  · linarith [show 8 * (err p b m i:ℝ) ≤ m by exact_mod_cast a]
  constructor
  · have z := Int.cast_le (R:=ℝ) |>.mpr b'
    push_cast at z
    linarith
  · have z := Int.cast_le (R:=ℝ) |>.mpr c
    push_cast at z
    linarith

def cube (n : ℕ) : Set (Vec n) := closedBall 0 1

theorem coord_bound {x : Vec n} (hx : x ∈ cube n) (i : Fin n) : |x i| ≤ 1 := by
  simpa only [Real.dist_eq,Pi.zero_apply,sub_zero] using
    (dist_le_pi_dist x 0 i).trans (mem_closedBall.mp hx)

theorem delta_bound (x y : Vec n) (i : Fin n) : |x i-y i| ≤ dist x y := by
  simpa only [Real.dist_eq] using dist_le_pi_dist x y i

theorem evalQ_lip {x y : Vec n} (hx : x ∈ cube n) (hy : y ∈ cube n)
    (l : List (Term n)) : |evalQ x l - evalQ y l| ≤ (mass l:ℝ) * (2*dist x y) := by
  induction l with
  | nil => simp [evalQ,mass]
  | cons t l ih =>
    obtain ⟨a,i,j⟩ := t
    have hm : |x i*x j-y i*y j| ≤ 2*dist x y := by
      rw [show x i*x j-y i*y j = x i*(x j-y j) + (x i-y i)*y j by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,two_mul]
      exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (coord_bound hx i)).trans
          (delta_bound x y j))
        ((mul_le_of_le_one_right (abs_nonneg _) (coord_bound hy j)).trans (delta_bound x y i))
    simp only [evalQ,mass,Int.cast_add,Int.cast_abs,add_mul]
    rw [show (a:ℝ)*x i*x j + evalQ x l - (a*y i*y j + evalQ y l) =
      a*(x i*x j-y i*y j)+(evalQ x l-evalQ y l) by ring]
    exact (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]; gcongr) ih)

theorem corrected_linear (p : System n) (b : Mat n) (m : ℤ) (x : Vec n) (i : Fin n) :
    (m:ℝ)*x i - linear b (linear p.a x) i =
      ∑ j, (residual p b m i j:ℝ)*x j := by
  simp only [linear_apply,residual,total_sum,Int.cast_sub,Int.cast_ite,Int.cast_zero,
    Int.cast_sum,Int.cast_mul,sub_mul,sum_sub_distrib,ite_mul,zero_mul,Fintype.sum_ite_eq']
  congr 1
  simp only [mul_sum,sum_mul,mul_assoc]
  exact sum_comm

theorem linear_error (H : Certified p b m) (x : Vec n) (i : Fin n) :
    |(m:ℝ)*x i - linear b (linear p.a x) i| ≤ ((m:ℝ)/8)*dist x 0 := by
  rw [corrected_linear]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (H.bounds i).1 dist_nonneg))
  rw [err,total_sum,Int.cast_sum,sum_mul]
  apply sum_le_sum
  intro j _
  rw [abs_mul,Int.cast_abs]
  exact mul_le_mul_of_nonneg_left (by simpa using delta_bound x 0 j) (abs_nonneg _)

theorem preconditioner_injective (H : Certified p b m) : Injective (linear b) := by
  have inj : Injective ((linear b).comp (linear p.a)) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    change linear b (linear p.a x) = 0 at hx
    have hp : (0:ℝ) < m := by exact_mod_cast H.pos
    have hd : dist x 0 ≤ dist x 0 / 8 := by
      apply (dist_pi_le_iff (by positivity)).mpr
      intro i
      have t := linear_error H x i
      rw [hx,Pi.zero_apply,sub_zero,abs_mul,abs_of_pos hp] at t
      rw [Real.dist_eq,Pi.zero_apply,sub_zero]
      exact le_of_mul_le_mul_left (by linarith only [t]) hp
    exact dist_eq_zero.mp (by linarith [show 0 ≤ dist x 0 from dist_nonneg])
  apply LinearMap.injective_iff_surjective.mpr
  intro y
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective inj y
  exact ⟨linear p.a x,hx⟩

end
end Quadratic
