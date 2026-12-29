module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Low-Compute Automated Certificate Checker (Prototype)

Key design innovations vs naive port of `measure.py`:
1. Zero `arcsin`/`arccos`, zero 157,080-entry lookup table, zero 10^112 Taylor integers.
2. Direct `sin`/`cos` monotonicity on `(0, π/2)` via 43-bit fixed-point Taylor bounds (scale `2^30`).
3. 2-way adaptive `KDTree` (split X or Y at exact integer midpoint) with unified `drop` and `arc` leaves
   bound directly to the root box inside Lean's kernel.
4. Full real-analysis closure to `MeasureTheory.volume` (Lebesgue measure on `[0, 2π)`),
   with `0 ≤ y` included in `Domain` and strict `r_idx` ordering preventing double-counting.
-/

namespace AutoPilot

open MeasureTheory Set Real

/-! ## Section 1: Elementary Domino Taylor Bounds on `[0, ∞)` (Zero Heavy Analysis) -/

private lemma le_of_deriv_nonneg_from_zero {f : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (deriv f t) t)
    (h0 : 0 ≤ f 0) (hd : ∀ t ≥ 0, 0 ≤ deriv f t) : ∀ x ≥ 0, 0 ≤ f x := by
  intro x hx
  have hdiff : Differentiable ℝ f := fun t => (hf t).differentiableAt
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn (fun t ht => hd t (le_of_lt (by simpa using ht)))
  exact h0.trans (hmono (le_refl 0) hx hx)

private lemma mono_step {f f' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t)
    (h0 : f 0 = 0) (hd : ∀ t ≥ 0, 0 ≤ f' t) : ∀ x ≥ 0, 0 ≤ f x := by
  apply le_of_deriv_nonneg_from_zero
  · intro t; rw [(hf t).deriv]; exact hf t
  · linarith
  · intro t ht; rw [(hf t).deriv]; exact hd t ht

private lemma taylor_step_aux :
    ∀ x ≥ (0 : ℝ),
      (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 ≤ Real.sin x) ∧
      (Real.sin x ≤ x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880) ∧
      (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 ≤ Real.cos x) ∧
      (Real.cos x ≤ 1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320) := by
  have hpow : ∀ (n : ℕ) (c : ℝ) (t : ℝ),
      HasDerivAt (fun u : ℝ => u ^ n / c) ((n : ℝ) * t ^ (n - 1) / c) t := fun n c t =>
    (hasDerivAt_pow n t).div_const c
  have h0 : ∀ x ≥ (0 : ℝ), 0 ≤ 1 - Real.cos x := fun x _ => sub_nonneg.mpr (Real.cos_le_one x)
  have h1 : ∀ x ≥ (0 : ℝ), 0 ≤ x - Real.sin x := by
    apply mono_step (f' := fun t => 1 - Real.cos t)
    · intro t; exact (hasDerivAt_id' t).sub (Real.hasDerivAt_sin t)
    · simp
    · exact h0
  have h2 : ∀ x ≥ (0 : ℝ), 0 ≤ Real.cos x - (1 - x^2/2) := by
    apply mono_step (f' := fun t => t - Real.sin t)
    · intro t
      have d := (Real.hasDerivAt_cos t).sub ((hasDerivAt_const t (1:ℝ)).sub (hpow 2 2 t))
      convert d using 1; ring
    · simp
    · exact h1
  have h3 : ∀ x ≥ (0 : ℝ), 0 ≤ Real.sin x - (x - x^3/6) := by
    apply mono_step (f' := fun t => Real.cos t - (1 - t^2/2))
    · intro t
      have d := (Real.hasDerivAt_sin t).sub ((hasDerivAt_id' t).sub (hpow 3 6 t))
      convert d using 1; ring
    · simp
    · exact h2
  have h4 : ∀ x ≥ (0 : ℝ), 0 ≤ (1 - x^2/2 + x^4/24) - Real.cos x := by
    apply mono_step (f' := fun t => Real.sin t - (t - t^3/6))
    · intro t
      have d := (((hasDerivAt_const t (1:ℝ)).sub (hpow 2 2 t)).add (hpow 4 24 t)).sub (Real.hasDerivAt_cos t)
      convert d using 1; ring
    · simp
    · exact h3
  have h5 : ∀ x ≥ (0 : ℝ), 0 ≤ (x - x^3/6 + x^5/120) - Real.sin x := by
    apply mono_step (f' := fun t => (1 - t^2/2 + t^4/24) - Real.cos t)
    · intro t
      have d := (((hasDerivAt_id' t).sub (hpow 3 6 t)).add (hpow 5 120 t)).sub (Real.hasDerivAt_sin t)
      convert d using 1; ring
    · simp
    · exact h4
  have h6 : ∀ x ≥ (0 : ℝ), 0 ≤ Real.cos x - (1 - x^2/2 + x^4/24 - x^6/720) := by
    apply mono_step (f' := fun t => (t - t^3/6 + t^5/120) - Real.sin t)
    · intro t
      have d := (Real.hasDerivAt_cos t).sub ((((hasDerivAt_const t (1:ℝ)).sub (hpow 2 2 t)).add (hpow 4 24 t)).sub (hpow 6 720 t))
      convert d using 1; ring
    · simp
    · exact h5
  have h7 : ∀ x ≥ (0 : ℝ), 0 ≤ Real.sin x - (x - x^3/6 + x^5/120 - x^7/5040) := by
    apply mono_step (f' := fun t => Real.cos t - (1 - t^2/2 + t^4/24 - t^6/720))
    · intro t
      have d := (Real.hasDerivAt_sin t).sub ((((hasDerivAt_id' t).sub (hpow 3 6 t)).add (hpow 5 120 t)).sub (hpow 7 5040 t))
      convert d using 1; ring
    · simp
    · exact h6
  have h8 : ∀ x ≥ (0 : ℝ), 0 ≤ (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320) - Real.cos x := by
    apply mono_step (f' := fun t => Real.sin t - (t - t^3/6 + t^5/120 - t^7/5040))
    · intro t
      have d := (((((hasDerivAt_const t (1:ℝ)).sub (hpow 2 2 t)).add (hpow 4 24 t)).sub (hpow 6 720 t)).add (hpow 8 40320 t)).sub (Real.hasDerivAt_cos t)
      convert d using 1; ring
    · simp
    · exact h7
  have h9 : ∀ x ≥ (0 : ℝ), 0 ≤ (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880) - Real.sin x := by
    apply mono_step (f' := fun t => (1 - t^2/2 + t^4/24 - t^6/720 + t^8/40320) - Real.cos t)
    · intro t
      have d := (((((hasDerivAt_id' t).sub (hpow 3 6 t)).add (hpow 5 120 t)).sub (hpow 7 5040 t)).add (hpow 9 362880 t)).sub (Real.hasDerivAt_sin t)
      convert d using 1; ring
    · simp
    · exact h8
  have h10 : ∀ x ≥ (0 : ℝ),
      0 ≤ Real.cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800) := by
    apply mono_step (f' := fun t => (t - t^3/6 + t^5/120 - t^7/5040 + t^9/362880) - Real.sin t)
    · intro t
      have d := (Real.hasDerivAt_cos t).sub ((((((hasDerivAt_const t (1:ℝ)).sub (hpow 2 2 t)).add (hpow 4 24 t)).sub (hpow 6 720 t)).add (hpow 8 40320 t)).sub (hpow 10 3628800 t))
      convert d using 1; ring
    · simp
    · exact h9
  have h11 : ∀ x ≥ (0 : ℝ),
      0 ≤ Real.sin x - (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800) := by
    apply mono_step
      (f' := fun t => Real.cos t - (1 - t^2/2 + t^4/24 - t^6/720 + t^8/40320 - t^10/3628800))
    · intro t
      have d := (Real.hasDerivAt_sin t).sub ((((((hasDerivAt_id' t).sub (hpow 3 6 t)).add (hpow 5 120 t)).sub (hpow 7 5040 t)).add (hpow 9 362880 t)).sub (hpow 11 39916800 t))
      convert d using 1; ring
    · simp
    · exact h10
  intro x hx
  exact ⟨sub_nonneg.mp (h11 x hx), sub_nonneg.mp (h9 x hx),
         sub_nonneg.mp (h10 x hx), sub_nonneg.mp (h8 x hx)⟩

/-! ## Section 2: 43-Bit Fixed-Point Kernel Trig Evaluator (Zero Lookup Table) -/

def M : ℕ := 4096
def Hlo : ℕ := 6433
def Hhi : ℕ := 6434
def TURN : ℕ := 4 * Hhi
def S : ℕ := 2^30  -- 1,073,741,824

def stepLo (t k v : ℕ) : ℕ := (v * t) / (k * M)
def stepHi (t k v : ℕ) : ℕ := (v * t + k * M - 1) / (k * M)

structure Trig4 where
  sLo : ℕ
  sHi : ℕ
  cLo : ℕ
  cHi : ℕ

/-- Computes `(sLo, sHi, cLo, cHi)` scaled by `S = 2^30` in 11 small 43-bit `Nat` ops. -/
def trig4 (t : ℕ) : Trig4 :=
  let a1 := stepLo t 1 S;   let b1 := stepHi t 1 S
  let a2 := stepLo t 2 a1;  let b2 := stepHi t 2 b1
  let a3 := stepLo t 3 a2;  let b3 := stepHi t 3 b2
  let a4 := stepLo t 4 a3;  let b4 := stepHi t 4 b3
  let a5 := stepLo t 5 a4;  let b5 := stepHi t 5 b4
  let a6 := stepLo t 6 a5;  let b6 := stepHi t 6 b5
  let a7 := stepLo t 7 a6;  let b7 := stepHi t 7 b6
  let a8 := stepLo t 8 a7;  let b8 := stepHi t 8 b7
  let a9 := stepLo t 9 a8;  let b9 := stepHi t 9 b8
  let _a10 := stepLo t 10 a9; let b10 := stepHi t 10 b9
  let b11 := stepHi t 11 b10
  { sLo := (a1 + a5 + a9) - (b3 + b7 + b11)
    sHi := min S ((b1 + b5 + b9) - (a3 + a7))
    cLo := (S + a4 + a8) - (b2 + b6 + b10)
    cHi := min S ((S + b4 + b8) - (a2 + a6)) }

private lemma stepLo_sound (t k v : ℕ) (hk : 0 < k) (r : ℝ)
    (hv : (v : ℝ) ≤ r) : ((stepLo t k v : ℕ) : ℝ) ≤ r * ((t : ℝ) / M) / k := by
  unfold stepLo
  have hM : (0 : ℝ) < (M : ℝ) := by unfold M; positivity
  have hden : (0 : ℝ) < (k : ℝ) * (M : ℝ) := by positivity
  have hdiv : (((v * t) / (k * M) : ℕ) : ℝ) ≤ ((v * t : ℕ) : ℝ) / ((k * M : ℕ) : ℝ) :=
    Nat.cast_div_le
  calc (((v * t) / (k * M) : ℕ) : ℝ)
      ≤ ((v : ℝ) * (t : ℝ)) / ((k : ℝ) * (M : ℝ)) := by simpa [Nat.cast_mul] using hdiv
    _ ≤ (r * (t : ℝ)) / ((k : ℝ) * (M : ℝ)) := by gcongr
    _ = r * ((t : ℝ) / M) / k := by ring

private lemma stepHi_sound (t k v : ℕ) (hk : 0 < k) (r : ℝ)
    (hv : r ≤ (v : ℝ)) : r * ((t : ℝ) / M) / k ≤ ((stepHi t k v : ℕ) : ℝ) := by
  unfold stepHi
  have hkm : 0 < k * M := Nat.mul_pos hk (by decide : 0 < M)
  have hceil : v * t ≤ ((v * t + k * M - 1) / (k * M)) * (k * M) := by
    have hq := Nat.div_add_mod (v * t + k * M - 1) (k * M)
    have hlt := Nat.mod_lt (v * t + k * M - 1) hkm
    rw [Nat.mul_comm] at hq
    omega
  have hcast : ((v : ℝ) * (t : ℝ)) ≤ (((v * t + k * M - 1) / (k * M) : ℕ) : ℝ) * ((k : ℝ) * (M : ℝ)) := by
    exact_mod_cast hceil
  have hM : (0 : ℝ) < (M : ℝ) := by unfold M; positivity
  have hden : (0 : ℝ) < (k : ℝ) * (M : ℝ) := by positivity
  rw [show r * ((t : ℝ) / M) / k = (r * (t : ℝ)) / ((k : ℝ) * (M : ℝ)) by ring]
  rw [div_le_iff₀ hden]
  calc r * (t : ℝ) ≤ (v : ℝ) * (t : ℝ) := by gcongr
    _ ≤ _ := hcast

private lemma nat_sub_cast_le (a b : ℕ) (x y : ℝ) (ha : (a : ℝ) ≤ x) (hb : y ≤ (b : ℝ)) :
    ∀ z : ℝ, 0 ≤ z → x - y ≤ z → ((a - b : ℕ) : ℝ) ≤ z := by
  intro z hz hle
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h]; linarith
  · have : a - b = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge h)
    rw [this, Nat.cast_zero]; exact hz

private lemma le_nat_sub_cast (a b : ℕ) (x y : ℝ) (ha : x ≤ (a : ℝ)) (hb : (b : ℝ) ≤ y) :
    x - y ≤ ((a - b : ℕ) : ℝ) := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h]; linarith
  · have : (a : ℝ) < (b : ℝ) := by exact_mod_cast (not_le.mp h)
    have h0 : (0 : ℝ) ≤ ((a - b : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith

lemma trig4_sound (t : ℕ) (ht : t ≤ Hlo) :
    let x : ℝ := (t : ℝ) / M
    let g := trig4 t
    (g.sLo : ℝ) / S ≤ Real.sin x ∧ Real.sin x ≤ (g.sHi : ℝ) / S ∧
    (g.cLo : ℝ) / S ≤ Real.cos x ∧ Real.cos x ≤ (g.cHi : ℝ) / S := by
  dsimp only [trig4]
  set x : ℝ := (t : ℝ) / M
  set a1 := stepLo t 1 S;   set b1 := stepHi t 1 S
  set a2 := stepLo t 2 a1;  set b2 := stepHi t 2 b1
  set a3 := stepLo t 3 a2;  set b3 := stepHi t 3 b2
  set a4 := stepLo t 4 a3;  set b4 := stepHi t 4 b3
  set a5 := stepLo t 5 a4;  set b5 := stepHi t 5 b4
  set a6 := stepLo t 6 a5;  set b6 := stepHi t 6 b5
  set a7 := stepLo t 7 a6;  set b7 := stepHi t 7 b6
  set a8 := stepLo t 8 a7;  set b8 := stepHi t 8 b7
  set a9 := stepLo t 9 a8;  set b9 := stepHi t 9 b8
  set b10 := stepHi t 10 b9
  set b11 := stepHi t 11 b10
  have hx0 : 0 ≤ x := by positivity
  have hpi : (Hlo : ℝ) / M < Real.pi / 2 := by
    have h := Real.pi_gt_d6
    unfold Hlo M; norm_num; linarith
  have hxpi : x ≤ Real.pi / 2 := by
    have : (t : ℝ) / M ≤ (Hlo : ℝ) / M := by gcongr
    linarith
  have hsin0 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [Real.pi_pos])
  have hcos0 : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hxpi⟩
  have hS : (0 : ℝ) < S := by unfold S; positivity
  obtain ⟨hsLo, hsHi, hcLo, hcHi⟩ := taylor_step_aux x hx0
  have ha1 : (a1 : ℝ) ≤ (S : ℝ) * x := by
    simpa [a1, x] using stepLo_sound t 1 S (by decide) (S : ℝ) (le_refl _)
  have hb1 : (S : ℝ) * x ≤ (b1 : ℝ) := by
    simpa [b1, x] using stepHi_sound t 1 S (by decide) (S : ℝ) (le_refl _)
  have ha2 : (a2 : ℝ) ≤ (S : ℝ) * (x^2 / 2) := by
    convert stepLo_sound t 2 a1 (by decide) _ ha1 using 1; ring
  have hb2 : (S : ℝ) * (x^2 / 2) ≤ (b2 : ℝ) := by
    convert stepHi_sound t 2 b1 (by decide) _ hb1 using 1; ring
  have ha3 : (a3 : ℝ) ≤ (S : ℝ) * (x^3 / 6) := by
    convert stepLo_sound t 3 a2 (by decide) _ ha2 using 1; ring
  have hb3 : (S : ℝ) * (x^3 / 6) ≤ (b3 : ℝ) := by
    convert stepHi_sound t 3 b2 (by decide) _ hb2 using 1; ring
  have ha4 : (a4 : ℝ) ≤ (S : ℝ) * (x^4 / 24) := by
    convert stepLo_sound t 4 a3 (by decide) _ ha3 using 1; ring
  have hb4 : (S : ℝ) * (x^4 / 24) ≤ (b4 : ℝ) := by
    convert stepHi_sound t 4 b3 (by decide) _ hb3 using 1; ring
  have ha5 : (a5 : ℝ) ≤ (S : ℝ) * (x^5 / 120) := by
    convert stepLo_sound t 5 a4 (by decide) _ ha4 using 1; ring
  have hb5 : (S : ℝ) * (x^5 / 120) ≤ (b5 : ℝ) := by
    convert stepHi_sound t 5 b4 (by decide) _ hb4 using 1; ring
  have ha6 : (a6 : ℝ) ≤ (S : ℝ) * (x^6 / 720) := by
    convert stepLo_sound t 6 a5 (by decide) _ ha5 using 1; ring
  have hb6 : (S : ℝ) * (x^6 / 720) ≤ (b6 : ℝ) := by
    convert stepHi_sound t 6 b5 (by decide) _ hb5 using 1; ring
  have ha7 : (a7 : ℝ) ≤ (S : ℝ) * (x^7 / 5040) := by
    convert stepLo_sound t 7 a6 (by decide) _ ha6 using 1; ring
  have hb7 : (S : ℝ) * (x^7 / 5040) ≤ (b7 : ℝ) := by
    convert stepHi_sound t 7 b6 (by decide) _ hb6 using 1; ring
  have ha8 : (a8 : ℝ) ≤ (S : ℝ) * (x^8 / 40320) := by
    convert stepLo_sound t 8 a7 (by decide) _ ha7 using 1; ring
  have hb8 : (S : ℝ) * (x^8 / 40320) ≤ (b8 : ℝ) := by
    convert stepHi_sound t 8 b7 (by decide) _ hb7 using 1; ring
  have ha9 : (a9 : ℝ) ≤ (S : ℝ) * (x^9 / 362880) := by
    convert stepLo_sound t 9 a8 (by decide) _ ha8 using 1; ring
  have hb9 : (S : ℝ) * (x^9 / 362880) ≤ (b9 : ℝ) := by
    convert stepHi_sound t 9 b8 (by decide) _ hb8 using 1; ring
  have hb10 : (S : ℝ) * (x^10 / 3628800) ≤ (b10 : ℝ) := by
    convert stepHi_sound t 10 b9 (by decide) _ hb9 using 1; ring
  have hb11 : (S : ℝ) * (x^11 / 39916800) ≤ (b11 : ℝ) := by
    convert stepHi_sound t 11 b10 (by decide) _ hb10 using 1; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hS]
    have hmul : (S : ℝ) * (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800) ≤ Real.sin x * S := by
      have := mul_le_mul_of_nonneg_left hsLo (le_of_lt hS); linarith
    apply nat_sub_cast_le _ _ ((S:ℝ)*(x + x^5/120 + x^9/362880))
      ((S:ℝ)*(x^3/6 + x^7/5040 + x^11/39916800))
    · push_cast; linarith
    · push_cast; linarith
    · positivity
    · linarith
  · rw [le_div_iff₀ hS]
    rw [Nat.cast_min, le_min_iff]
    refine ⟨by have := mul_le_mul_of_nonneg_right (Real.sin_le_one x) (le_of_lt hS); linarith, ?_⟩
    have hmul : Real.sin x * S ≤ (S : ℝ) * (x + x^5/120 + x^9/362880) - (S : ℝ) * (x^3/6 + x^7/5040) := by
      have := mul_le_mul_of_nonneg_left hsHi (le_of_lt hS); linarith
    refine hmul.trans (le_nat_sub_cast _ _ _ _ ?_ ?_)
    · push_cast; linarith
    · push_cast; linarith
  · rw [div_le_iff₀ hS]
    have hmul : (S : ℝ) * (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800) ≤ Real.cos x * S := by
      have := mul_le_mul_of_nonneg_left hcLo (le_of_lt hS); linarith
    apply nat_sub_cast_le _ _ ((S:ℝ)*(1 + x^4/24 + x^8/40320))
      ((S:ℝ)*(x^2/2 + x^6/720 + x^10/3628800))
    · push_cast; linarith
    · push_cast; linarith
    · positivity
    · linarith
  · rw [le_div_iff₀ hS]
    rw [Nat.cast_min, le_min_iff]
    refine ⟨by have := mul_le_mul_of_nonneg_right (Real.cos_le_one x) (le_of_lt hS); linarith, ?_⟩
    have hmul : Real.cos x * S ≤ (S : ℝ) * (1 + x^4/24 + x^8/40320) - (S : ℝ) * (x^2/2 + x^6/720) := by
      have := mul_le_mul_of_nonneg_left hcHi (le_of_lt hS); linarith
    refine hmul.trans (le_nat_sub_cast _ _ _ _ ?_ ?_)
    · push_cast; linarith
    · push_cast; linarith

/-! ## Section 3: Exact Problem Constants, Domain, and Real Arc Measure -/

def scale : ℕ := 100000 * 2^22
def halfN : ℤ := 50000 * 2^22

def radiusNum (idx : ℕ) : ℕ :=
  match idx with
  | 0 => 120 | 1 => 180 | 2 => 540 | 3 => 900 | 4 => 930 | 5 => 970
  | 6 => 1000 | 7 => 1040 | 8 => 1090 | 9 => 1120 | 10 => 1175 | _ => 0

def weightNum (idx : ℕ) : ℕ :=
  match idx with
  | 0 => 30028 | 1 => 25273 | 2 => 274644 | 3 => 50879 | 4 => 25699 | 5 => 24422
  | 6 => 22403 | 7 => 27449 | 8 => 54292 | 9 => 43834 | 10 => 421076 | _ => 0

def boundNum (k : ℕ) : ℕ :=
  match k with
  | 0 => 154900 | 1 => 133300 | _ => 67000

/-- Scaled radius `R = r_i * N` (exact since `1000 ∣ scale`). -/
def radiusScaled (idx : ℕ) : ℕ := radiusNum idx * (scale / 1000)

/-- The subset of angles `θ ∈ [0, 2π)` where the circle of radius `r` hits the unit square at `(x,y)`. -/
def hitSet (r x y : ℝ) : Set ℝ :=
  {θ ∈ Ico 0 (2 * Real.pi) | |r * Real.cos θ - x| ≤ 1/2 ∧ |r * Real.sin θ - y| ≤ 1/2}

/-- Total weighted arc measure (in radians) across the 11 fixed circles. -/
noncomputable def weightedMeasure (x y : ℝ) : ℝ :=
  ∑ idx ∈ Finset.range 11,
    (weightNum idx : ℝ) * (volume (hitSet ((radiusNum idx : ℝ) / 1000) x y)).toReal

/-- Necessary real domain (in unscaled coordinates), INCLUDING `0 ≤ y`! -/
def RealDomain (k : ℕ) (x y : ℝ) : Prop :=
  0 ≤ y ∧ y ≤ x ∧ (2*x + 1)^2 + (2*y + 1)^2 ≤ 18 ∧
  (k < 2 → x^2 + y^2 ≤ 1) ∧ (k = 0 → 100000 * x ≤ 80657)

structure Box where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def Inside (q : Box) (x y : ℝ) : Prop :=
  (q.a : ℝ) ≤ (scale : ℝ) * x ∧ (scale : ℝ) * x ≤ (q.b : ℝ) ∧
  (q.c : ℝ) ≤ (scale : ℝ) * y ∧ (scale : ℝ) * y ≤ (q.d : ℝ)

def rootBox : Box := ⟨0, 2 * scale, 0, 2 * scale⟩

theorem domain_in_root (k : ℕ) (x y : ℝ) (h : RealDomain k x y) : Inside rootBox x y := by
  obtain ⟨hy0, hyx, hwall, _, _⟩ := h
  have hx0 : 0 ≤ x := hy0.trans hyx
  have hx2 : x ≤ 2 := by nlinarith
  have hy2 : y ≤ 2 := hyx.trans hx2
  have hN : (0 : ℝ) ≤ scale := Nat.cast_nonneg _
  refine ⟨by simp [rootBox]; positivity, ?_, by simp [rootBox]; positivity, ?_⟩
  · simp only [rootBox, Nat.cast_mul, Nat.cast_ofNat]; nlinarith
  · simp only [rootBox, Nat.cast_mul, Nat.cast_ofNat]; nlinarith

/-! ## Section 4: Discard Rule + Direct-Trig Arc Witness Rule -/

def dropBox (k : ℕ) (q : Box) : Bool :=
  let N := scale
  decide (q.b < q.c ∨ (2*q.a + N)^2 + (2*q.c + N)^2 > 18*N*N ∨
    (k < 2 ∧ q.a*q.a + q.c*q.c > N*N) ∨ (k = 0 ∧ 100000*q.a > 80657*N))

theorem dropBox_sound (k : ℕ) (q : Box) (x y : ℝ) (hin : Inside q x y)
    (hok : dropBox k q = true) : ¬RealDomain k x y := by
  obtain ⟨ha, hb, hc, _⟩ := hin
  rintro ⟨hy0, hyx, hwall, hinner, hnarrow⟩
  have hN : (0 : ℝ) < scale := by unfold scale; positivity
  have hxa : (q.a : ℝ) ≤ (scale : ℝ) * x := ha
  have hxc : (q.c : ℝ) ≤ (scale : ℝ) * y := hc
  unfold dropBox at hok; dsimp only at hok
  rcases of_decide_eq_true hok with h | h | ⟨hk, h⟩ | ⟨hk, h⟩
  · have : (q.c : ℝ) ≤ (q.b : ℝ) := by nlinarith
    exact h.not_ge (by exact_mod_cast this)
  · apply h.not_ge
    have hw : (2 * ((scale:ℝ)*x) + scale)^2 + (2 * ((scale:ℝ)*y) + scale)^2 ≤ 18 * (scale:ℝ) * scale := by
      have hmul := mul_le_mul_of_nonneg_left hwall (sq_nonneg (scale : ℝ))
      linarith [show (2 * ((scale:ℝ)*x) + scale)^2 + (2 * ((scale:ℝ)*y) + scale)^2 =
          (scale:ℝ)^2 * ((2*x + 1)^2 + (2*y + 1)^2) by ring]
    have hbnd : (2*(q.a:ℝ) + scale)^2 + (2*(q.c:ℝ) + scale)^2 ≤ 18*(scale:ℝ)*scale := by
      apply le_trans _ hw; gcongr
    exact_mod_cast hbnd
  · apply h.not_ge
    have hi : ((scale:ℝ)*x)^2 + ((scale:ℝ)*y)^2 ≤ (scale:ℝ)^2 := by
      have hmul := mul_le_mul_of_nonneg_left (hinner hk) (sq_nonneg (scale : ℝ))
      linarith [show ((scale:ℝ)*x)^2 + ((scale:ℝ)*y)^2 = (scale:ℝ)^2 * (x^2 + y^2) by ring]
    have hbnd : (q.a:ℝ)*q.a + (q.c:ℝ)*q.c ≤ (scale:ℝ)*scale := by
      have h1 : (q.a:ℝ)*q.a ≤ ((scale:ℝ)*x)^2 := by
        have := mul_self_le_mul_self (Nat.cast_nonneg q.a) hxa; linarith
      have h2 : (q.c:ℝ)*q.c ≤ ((scale:ℝ)*y)^2 := by
        have := mul_self_le_mul_self (Nat.cast_nonneg q.c) hxc; linarith
      linarith
    exact_mod_cast hbnd
  · apply h.not_ge
    have h1 : (q.a : ℝ) * 100000 ≤ ((scale : ℝ) * x) * 100000 :=
      mul_le_mul_of_nonneg_right hxa (by norm_num)
    have h2 : (scale : ℝ) * (100000 * x) ≤ (scale : ℝ) * 80657 :=
      mul_le_mul_of_nonneg_left (hnarrow hk) (le_of_lt hN)
    have hbnd : 100000 * (q.a : ℝ) ≤ 80657 * (scale : ℝ) := by linarith
    exact_mod_cast hbnd

/-- Check that `(p/M, u/M)` fits inside `[l, ux] × [j, ky]` at scaled radius `R`. -/
def checkQuad (R : ℕ) (l ux j ky : ℤ) (p u : ℕ) : Bool :=
  if p < u ∧ u ≤ Hlo then
    let gp := trig4 p
    let gu := trig4 u
    let Rs : ℤ := R
    let Ss : ℤ := S
    decide (l * Ss ≤ Rs * (gu.cLo : ℤ) ∧ Rs * (gp.cHi : ℤ) ≤ ux * Ss ∧
            j * Ss ≤ Rs * (gp.sLo : ℤ) ∧ Rs * (gu.sHi : ℤ) ≤ ky * Ss)
  else
    false

/-- One active radius entry in an arc leaf: `(idx, p0, u0, p1, u1, p2, u2, p3, u3)`. -/
structure RadEntry where
  idx : ℕ
  p0 : ℕ
  u0 : ℕ
  p1 : ℕ
  u1 : ℕ
  p2 : ℕ
  u2 : ℕ
  p3 : ℕ
  u3 : ℕ

def quadGain (R : ℕ) (l ux j ky : ℤ) (p u : ℕ) : ℕ :=
  if p = 0 ∧ u = 0 then 0
  else if checkQuad R l ux j ky p u then u - p
  else 0

def evalEntry (q : Box) (e : RadEntry) : ℕ :=
  let R := radiusScaled e.idx
  let a : ℤ := q.a; let b : ℤ := q.b; let c : ℤ := q.c; let d : ℤ := q.d
  let lPos := b - halfN; let uPos := a + halfN
  let lNeg := -a - halfN; let uNeg := -b + halfN
  let jPos := d - halfN; let kPos := c + halfN
  let jNeg := -c - halfN; let kNeg := -d + halfN
  let g0 := quadGain R lPos uPos jPos kPos e.p0 e.u0
  let g1 := quadGain R lNeg uNeg jPos kPos e.p1 e.u1
  let g2 := quadGain R lNeg uNeg jNeg kNeg e.p2 e.u2
  let g3 := quadGain R lPos uPos jNeg kNeg e.p3 e.u3
  weightNum e.idx * (g0 + g1 + g2 + g3)

/-- Check strictly increasing `idx < 11` and accumulate weighted arc gain. -/
def checkEntries (q : Box) (minIdx : ℕ) : List RadEntry → Option ℕ
  | [] => some 0
  | e :: es =>
    if minIdx ≤ e.idx ∧ e.idx < 11 then
      match checkEntries q (e.idx + 1) es with
      | some rest => some (evalEntry q e + rest)
      | none => none
    else none

def checkArcLeaf (k : ℕ) (q : Box) (es : List RadEntry) : Bool :=
  match checkEntries q 0 es with
  | some tot => decide (boundNum k * TURN ≤ tot)
  | none => false

/-! ### Soundness of `checkQuad` and `evalEntry` into `MeasureTheory.volume` -/

private lemma checkQuad_rect (R : ℕ) (l ux j ky : ℤ) (p u : ℕ)
    (hok : checkQuad R l ux j ky p u = true)
    (θ : ℝ) (hθ : θ ∈ Ioo ((p : ℝ) / M) ((u : ℝ) / M)) :
    (l : ℝ) ≤ (R : ℝ) * Real.cos θ ∧ (R : ℝ) * Real.cos θ ≤ (ux : ℝ) ∧
    (j : ℝ) ≤ (R : ℝ) * Real.sin θ ∧ (R : ℝ) * Real.sin θ ≤ (ky : ℝ) := by
  unfold checkQuad at hok
  split_ifs at hok with hpu
  rcases hpu with ⟨hlt, huH⟩
  have hpH : p ≤ Hlo := le_trans (le_of_lt hlt) huH
  obtain ⟨h1, h2, h3, h4⟩ := of_decide_eq_true hok
  have hS : (0 : ℝ) < S := by unfold S; positivity
  have hpi : (Hlo : ℝ) / M < Real.pi / 2 := by
    have h := Real.pi_gt_d6; unfold Hlo M; norm_num; linarith
  have hp0 : (0 : ℝ) ≤ (p : ℝ) / M := by positivity
  have hu0 : (0 : ℝ) ≤ (u : ℝ) / M := by positivity
  have huPi : (u : ℝ) / M ≤ Real.pi / 2 := by
    have : (u : ℝ) / M ≤ (Hlo : ℝ) / M := by gcongr
    linarith
  have hθ0 : 0 ≤ θ := hp0.trans (le_of_lt hθ.1)
  have hθpi : θ ≤ Real.pi / 2 := (le_of_lt hθ.2).trans huPi
  -- Monotonicity of `sin` and anti-monotonicity of `cos` on `[0, π/2]`
  have hsin_lo : Real.sin ((p : ℝ) / M) ≤ Real.sin θ :=
    Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], (le_of_lt hθ.1).trans hθpi⟩
      ⟨by linarith [Real.pi_pos], hθpi⟩ (le_of_lt hθ.1)
  have hsin_hi : Real.sin θ ≤ Real.sin ((u : ℝ) / M) :=
    Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], hθpi⟩
      ⟨by linarith [Real.pi_pos], huPi⟩ (le_of_lt hθ.2)
  have hcos_lo : Real.cos ((u : ℝ) / M) ≤ Real.cos θ :=
    Real.strictAntiOn_cos.antitoneOn ⟨hθ0, hθpi.trans (by linarith [Real.pi_pos])⟩
      ⟨hp0.trans (le_of_lt (hθ.1.trans hθ.2)), huPi.trans (by linarith [Real.pi_pos])⟩
      (le_of_lt hθ.2)
  have hcos_hi : Real.cos θ ≤ Real.cos ((p : ℝ) / M) :=
    Real.strictAntiOn_cos.antitoneOn ⟨hp0, ((le_of_lt hθ.1).trans hθpi).trans (by linarith [Real.pi_pos])⟩
      ⟨hθ0, hθpi.trans (by linarith [Real.pi_pos])⟩ (le_of_lt hθ.1)
  obtain ⟨gp_sLo, gp_sHi, gp_cLo, gp_cHi⟩ := trig4_sound p hpH
  obtain ⟨gu_sLo, gu_sHi, gu_cLo, gu_cHi⟩ := trig4_sound u huH
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have h1r : (l : ℝ) * S ≤ (R : ℝ) * ((trig4 u).cLo : ℝ) := by exact_mod_cast h1
  have h2r : (R : ℝ) * ((trig4 p).cHi : ℝ) ≤ (ux : ℝ) * S := by exact_mod_cast h2
  have h3r : (j : ℝ) * S ≤ (R : ℝ) * ((trig4 p).sLo : ℝ) := by exact_mod_cast h3
  have h4r : (R : ℝ) * ((trig4 u).sHi : ℝ) ≤ (ky : ℝ) * S := by exact_mod_cast h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : (l : ℝ) ≤ (R : ℝ) * (((trig4 u).cLo : ℝ) / S) := by rw [← mul_div_assoc, le_div_iff₀ hS]; exact h1r
    nlinarith
  · have : (R : ℝ) * (((trig4 p).cHi : ℝ) / S) ≤ (ux : ℝ) := by rw [← mul_div_assoc, div_le_iff₀ hS]; exact h2r
    nlinarith
  · have : (j : ℝ) ≤ (R : ℝ) * (((trig4 p).sLo : ℝ) / S) := by rw [← mul_div_assoc, le_div_iff₀ hS]; exact h3r
    nlinarith
  · have : (R : ℝ) * (((trig4 u).sHi : ℝ) / S) ≤ (ky : ℝ) := by rw [← mul_div_assoc, div_le_iff₀ hS]; exact h4r
    nlinarith

private lemma radiusScaled_eq (idx : ℕ) :
    (radiusScaled idx : ℝ) = (scale : ℝ) * ((radiusNum idx : ℝ) / 1000) := by
  unfold radiusScaled scale
  push_cast
  ring

private lemma halfN_eq : (halfN : ℝ) = (scale : ℝ) * (1 / 2 : ℝ) := by
  unfold halfN scale
  push_cast
  ring

private lemma hit_of_scaled {r x y : ℝ} {q : Box} {θ : ℝ}
    (hin : Inside q x y)
    (hθ0 : 0 ≤ θ) (hθ2 : θ < 2 * Real.pi)
    (hcx1 : ((q.b : ℤ) - halfN : ℝ) ≤ (scale : ℝ) * (r * Real.cos θ))
    (hcx2 : (scale : ℝ) * (r * Real.cos θ) ≤ ((q.a : ℤ) + halfN : ℝ))
    (hsy1 : ((q.d : ℤ) - halfN : ℝ) ≤ (scale : ℝ) * (r * Real.sin θ))
    (hsy2 : (scale : ℝ) * (r * Real.sin θ) ≤ ((q.c : ℤ) + halfN : ℝ)) :
    θ ∈ hitSet r x y := by
  obtain ⟨ha, hb, hc, hd⟩ := hin
  have hN : (0 : ℝ) < scale := by unfold scale; positivity
  rw [halfN_eq] at hcx1 hcx2 hsy1 hsy2
  push_cast at hcx1 hcx2 hsy1 hsy2
  refine ⟨⟨hθ0, hθ2⟩, ?_, ?_⟩
  · rw [abs_le]; constructor
    · have : (scale : ℝ) * (-(1/2 : ℝ)) ≤ (scale : ℝ) * (r * Real.cos θ - x) := by linarith
      exact le_of_mul_le_mul_left this hN
    · have : (scale : ℝ) * (r * Real.cos θ - x) ≤ (scale : ℝ) * (1/2 : ℝ) := by linarith
      exact le_of_mul_le_mul_left this hN
  · rw [abs_le]; constructor
    · have : (scale : ℝ) * (-(1/2 : ℝ)) ≤ (scale : ℝ) * (r * Real.sin θ - y) := by linarith
      exact le_of_mul_le_mul_left this hN
    · have : (scale : ℝ) * (r * Real.sin θ - y) ≤ (scale : ℝ) * (1/2 : ℝ) := by linarith
      exact le_of_mul_le_mul_left this hN

private lemma evalEntry_sound (q : Box) (x y : ℝ) (hin : Inside q x y) (e : RadEntry) :
    ((evalEntry q e : ℕ) : ℝ) / M ≤
      (weightNum e.idx : ℝ) * (volume (hitSet ((radiusNum e.idx : ℝ) / 1000) x y)).toReal := by
  set r : ℝ := (radiusNum e.idx : ℝ) / 1000
  set R : ℕ := radiusScaled e.idx
  have hReq : (R : ℝ) = (scale : ℝ) * r := radiusScaled_eq e.idx
  have hM : (0 : ℝ) < M := by unfold M; positivity
  have hpi : (Hlo : ℝ) / M < Real.pi / 2 := by
    have h := Real.pi_gt_d6; unfold Hlo M; norm_num; linarith
  -- Define the four quadrant open intervals (empty when gain = 0)
  let a : ℤ := q.a; let b : ℤ := q.b; let c : ℤ := q.c; let d : ℤ := q.d
  let lPos := b - halfN; let uPos := a + halfN
  let lNeg := -a - halfN; let uNeg := -b + halfN
  let jPos := d - halfN; let kPos := c + halfN
  let jNeg := -c - halfN; let kNeg := -d + halfN
  let g0 := quadGain R lPos uPos jPos kPos e.p0 e.u0
  let g1 := quadGain R lNeg uNeg jPos kPos e.p1 e.u1
  let g2 := quadGain R lNeg uNeg jNeg kNeg e.p2 e.u2
  let g3 := quadGain R lPos uPos jNeg kNeg e.p3 e.u3
  let I0 : Set ℝ := if g0 = 0 then ∅ else Ioo ((e.p0 : ℝ) / M) ((e.u0 : ℝ) / M)
  let I1 : Set ℝ := if g1 = 0 then ∅ else Ioo (Real.pi - (e.u1 : ℝ) / M) (Real.pi - (e.p1 : ℝ) / M)
  let I2 : Set ℝ := if g2 = 0 then ∅ else Ioo (Real.pi + (e.p2 : ℝ) / M) (Real.pi + (e.u2 : ℝ) / M)
  let I3 : Set ℝ := if g3 = 0 then ∅ else Ioo (2 * Real.pi - (e.u3 : ℝ) / M) (2 * Real.pi - (e.p3 : ℝ) / M)
  -- Helper: extract checkQuad = true and bounds when quadGain ≠ 0
  have hgain_info : ∀ (l ux j ky : ℤ) (p u : ℕ), quadGain R l ux j ky p u ≠ 0 →
      checkQuad R l ux j ky p u = true ∧ p < u ∧ u ≤ Hlo ∧ quadGain R l ux j ky p u = u - p := by
    intro l ux j ky p u hne
    unfold quadGain at hne ⊢
    split_ifs at hne ⊢ with h0 hcq
    · contradiction
    · have hcq' := hcq; unfold checkQuad at hcq'; split_ifs at hcq' with hpu
      exact ⟨hcq, hpu.1, hpu.2, rfl⟩
    · contradiction
  -- Subsets of `hitSet r x y` and quadrant intervals
  have hI0_sub : I0 ⊆ hitSet r x y ∧ I0 ⊆ Ioo 0 (Real.pi / 2) := by
    by_cases h : g0 = 0
    · simp [I0, h]
    · obtain ⟨hcq, hlt, huH, _⟩ := hgain_info _ _ _ _ _ _ h
      have hp0 : (0 : ℝ) ≤ (e.p0 : ℝ) / M := by positivity
      have huPi : (e.u0 : ℝ) / M < Real.pi / 2 := lt_of_le_of_lt (by gcongr) hpi
      simp only [I0, h, ↓reduceIte]
      refine ⟨fun θ hθ => ?_, fun θ hθ => ⟨lt_of_le_of_lt hp0 hθ.1, lt_trans hθ.2 huPi⟩⟩
      obtain ⟨h1, h2, h3, h4⟩ := checkQuad_rect R _ _ _ _ _ _ hcq θ hθ
      rw [hReq] at h1 h2 h3 h4
      exact hit_of_scaled hin (le_of_lt (lt_of_le_of_lt hp0 hθ.1))
        (by linarith [hθ.2, Real.pi_pos])
        (by push_cast [lPos, a, b] at h1; push_cast; linarith)
        (by push_cast [uPos, a, b] at h2; push_cast; linarith)
        (by push_cast [jPos, c, d] at h3; push_cast; linarith)
        (by push_cast [kPos, c, d] at h4; push_cast; linarith)
  have hI1_sub : I1 ⊆ hitSet r x y ∧ I1 ⊆ Ioo (Real.pi / 2) Real.pi := by
    by_cases h : g1 = 0
    · simp [I1, h]
    · obtain ⟨hcq, hlt, huH, _⟩ := hgain_info _ _ _ _ _ _ h
      have hp0 : (0 : ℝ) ≤ (e.p1 : ℝ) / M := by positivity
      have huPi : (e.u1 : ℝ) / M < Real.pi / 2 := lt_of_le_of_lt (by gcongr) hpi
      simp only [I1, h, ↓reduceIte]
      refine ⟨fun φ hφ => ?_, fun φ hφ => ⟨by linarith [hφ.1], by linarith [hφ.2]⟩⟩
      have hθ : Real.pi - φ ∈ Ioo ((e.p1 : ℝ) / M) ((e.u1 : ℝ) / M) := ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
      obtain ⟨h1, h2, h3, h4⟩ := checkQuad_rect R _ _ _ _ _ _ hcq (Real.pi - φ) hθ
      rw [hReq, Real.cos_pi_sub] at h1 h2; rw [hReq, Real.sin_pi_sub] at h3 h4
      refine hit_of_scaled hin (by linarith [hφ.1, Real.pi_pos]) (by linarith [hφ.2, Real.pi_pos])
        ?_ ?_ ?_ ?_
      · push_cast [uNeg, a, b] at h2; push_cast; linarith
      · push_cast [lNeg, a, b] at h1; push_cast; linarith
      · push_cast [jPos, c, d] at h3; push_cast; linarith
      · push_cast [kPos, c, d] at h4; push_cast; linarith
  have hI2_sub : I2 ⊆ hitSet r x y ∧ I2 ⊆ Ioo Real.pi (3 * Real.pi / 2) := by
    by_cases h : g2 = 0
    · simp [I2, h]
    · obtain ⟨hcq, hlt, huH, _⟩ := hgain_info _ _ _ _ _ _ h
      have hp0 : (0 : ℝ) ≤ (e.p2 : ℝ) / M := by positivity
      have huPi : (e.u2 : ℝ) / M < Real.pi / 2 := lt_of_le_of_lt (by gcongr) hpi
      simp only [I2, h, ↓reduceIte]
      refine ⟨fun φ hφ => ?_, fun φ hφ => ⟨by linarith [hφ.1], by linarith [hφ.2]⟩⟩
      have hθ : φ - Real.pi ∈ Ioo ((e.p2 : ℝ) / M) ((e.u2 : ℝ) / M) := ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
      obtain ⟨h1, h2, h3, h4⟩ := checkQuad_rect R _ _ _ _ _ _ hcq (φ - Real.pi) hθ
      have hcos : Real.cos (φ - Real.pi) = -Real.cos φ := by
        rw [show φ - Real.pi = -(Real.pi - φ) by ring, Real.cos_neg, Real.cos_pi_sub]
      have hsin : Real.sin (φ - Real.pi) = -Real.sin φ := by
        rw [show φ - Real.pi = -(Real.pi - φ) by ring, Real.sin_neg, Real.sin_pi_sub]
      rw [hReq, hcos] at h1 h2; rw [hReq, hsin] at h3 h4
      refine hit_of_scaled hin (by linarith [hφ.1, Real.pi_pos]) (by linarith [hφ.2, Real.pi_pos])
        ?_ ?_ ?_ ?_
      · push_cast [uNeg, a, b] at h2; push_cast; linarith
      · push_cast [lNeg, a, b] at h1; push_cast; linarith
      · push_cast [kNeg, c, d] at h4; push_cast; linarith
      · push_cast [jNeg, c, d] at h3; push_cast; linarith
  have hI3_sub : I3 ⊆ hitSet r x y ∧ I3 ⊆ Ioo (3 * Real.pi / 2) (2 * Real.pi) := by
    by_cases h : g3 = 0
    · simp [I3, h]
    · obtain ⟨hcq, hlt, huH, _⟩ := hgain_info _ _ _ _ _ _ h
      have hp0 : (0 : ℝ) ≤ (e.p3 : ℝ) / M := by positivity
      have huPi : (e.u3 : ℝ) / M < Real.pi / 2 := lt_of_le_of_lt (by gcongr) hpi
      simp only [I3, h, ↓reduceIte]
      refine ⟨fun φ hφ => ?_, fun φ hφ => ⟨by linarith [hφ.1], by linarith [hφ.2]⟩⟩
      have hθ : 2 * Real.pi - φ ∈ Ioo ((e.p3 : ℝ) / M) ((e.u3 : ℝ) / M) := ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
      obtain ⟨h1, h2, h3, h4⟩ := checkQuad_rect R _ _ _ _ _ _ hcq (2 * Real.pi - φ) hθ
      rw [hReq, Real.cos_two_pi_sub] at h1 h2; rw [hReq, Real.sin_two_pi_sub] at h3 h4
      refine hit_of_scaled hin (by linarith [hφ.1, Real.pi_pos]) (by linarith [hφ.2, Real.pi_pos])
        ?_ ?_ ?_ ?_
      · push_cast [lPos, a, b] at h1; push_cast; linarith
      · push_cast [uPos, a, b] at h2; push_cast; linarith
      · push_cast [kNeg, c, d] at h4; push_cast; linarith
      · push_cast [jNeg, c, d] at h3; push_cast; linarith
  -- Volumes of each I0..I3
  have hv0 : volume I0 = ENNReal.ofReal ((g0 : ℝ) / M) := by
    by_cases h : g0 = 0
    · simp [I0, h]
    · obtain ⟨_, hlt, _, hge⟩ := hgain_info _ _ _ _ _ _ h
      simp only [I0, h, ↓reduceIte, Real.volume_Ioo]
      congr 1; rw [show g0 = e.u0 - e.p0 from hge, Nat.cast_sub (le_of_lt hlt)]; ring
  have hv1 : volume I1 = ENNReal.ofReal ((g1 : ℝ) / M) := by
    by_cases h : g1 = 0
    · simp [I1, h]
    · obtain ⟨_, hlt, _, hge⟩ := hgain_info _ _ _ _ _ _ h
      simp only [I1, h, ↓reduceIte, Real.volume_Ioo]
      congr 1; rw [show g1 = e.u1 - e.p1 from hge, Nat.cast_sub (le_of_lt hlt)]; ring
  have hv2 : volume I2 = ENNReal.ofReal ((g2 : ℝ) / M) := by
    by_cases h : g2 = 0
    · simp [I2, h]
    · obtain ⟨_, hlt, _, hge⟩ := hgain_info _ _ _ _ _ _ h
      simp only [I2, h, ↓reduceIte, Real.volume_Ioo]
      congr 1; rw [show g2 = e.u2 - e.p2 from hge, Nat.cast_sub (le_of_lt hlt)]; ring
  have hv3 : volume I3 = ENNReal.ofReal ((g3 : ℝ) / M) := by
    by_cases h : g3 = 0
    · simp [I3, h]
    · obtain ⟨_, hlt, _, hge⟩ := hgain_info _ _ _ _ _ _ h
      simp only [I3, h, ↓reduceIte, Real.volume_Ioo]
      congr 1; rw [show g3 = e.u3 - e.p3 from hge, Nat.cast_sub (le_of_lt hlt)]; ring
  -- Measurability & pairwise disjointness
  have hm0 : MeasurableSet I0 := by by_cases h : g0 = 0 <;> simp [I0, h, measurableSet_Ioo]
  have hm1 : MeasurableSet I1 := by by_cases h : g1 = 0 <;> simp [I1, h, measurableSet_Ioo]
  have hm2 : MeasurableSet I2 := by by_cases h : g2 = 0 <;> simp [I2, h, measurableSet_Ioo]
  have hm3 : MeasurableSet I3 := by by_cases h : g3 = 0 <;> simp [I3, h, measurableSet_Ioo]
  have hd01 : Disjoint I0 I1 := Set.disjoint_left.mpr fun t h0 h1 => by
    have := (hI0_sub.2 h0).2; have := (hI1_sub.2 h1).1; linarith
  have hd01_2 : Disjoint (I0 ∪ I1) I2 := Set.disjoint_left.mpr fun t h01 h2 => by
    have ht2 := (hI2_sub.2 h2).1
    rcases h01 with h0 | h1
    · have := (hI0_sub.2 h0).2; linarith [Real.pi_pos]
    · have := (hI1_sub.2 h1).2; linarith
  have hd012_3 : Disjoint (I0 ∪ I1 ∪ I2) I3 := Set.disjoint_left.mpr fun t h012 h3 => by
    have ht3 := (hI3_sub.2 h3).1
    rcases h012 with (h0 | h1) | h2
    · have := (hI0_sub.2 h0).2; linarith [Real.pi_pos]
    · have := (hI1_sub.2 h1).2; linarith [Real.pi_pos]
    · have := (hI2_sub.2 h2).2; linarith
  have hunion : I0 ∪ I1 ∪ I2 ∪ I3 ⊆ hitSet r x y := by
    intro t ht
    rcases ht with ((h | h) | h) | h
    · exact hI0_sub.1 h
    · exact hI1_sub.1 h
    · exact hI2_sub.1 h
    · exact hI3_sub.1 h
  have hvol_le : volume (I0 ∪ I1 ∪ I2 ∪ I3) ≤ volume (hitSet r x y) := measure_mono hunion
  have hvol_eq : volume (I0 ∪ I1 ∪ I2 ∪ I3) =
      ENNReal.ofReal (((g0 + g1 + g2 + g3 : ℕ) : ℝ) / M) := by
    rw [measure_union hd012_3 hm3, measure_union hd01_2 hm2, measure_union hd01 hm1,
        hv0, hv1, hv2, hv3]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; push_cast; ring
  have hfin : volume (hitSet r x y) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (fun θ hθ => hθ.1 : hitSet r x y ⊆ Ico 0 (2 * Real.pi)))
    rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  have htoReal : (((g0 + g1 + g2 + g3 : ℕ) : ℝ) / M) ≤ (volume (hitSet r x y)).toReal := by
    rw [← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ ((g0 + g1 + g2 + g3 : ℕ) : ℝ) / M), ← hvol_eq]
    exact ENNReal.toReal_mono hfin hvol_le
  change ((weightNum e.idx * (g0 + g1 + g2 + g3) : ℕ) : ℝ) / M ≤ _
  rw [Nat.cast_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left htoReal (Nat.cast_nonneg _)

private lemma checkEntries_sound (q : Box) (x y : ℝ) (hin : Inside q x y) :
    ∀ (es : List RadEntry) (minIdx tot : ℕ),
      checkEntries q minIdx es = some tot →
      (tot : ℝ) / M ≤
        ∑ idx ∈ (Finset.range 11).filter (fun i => minIdx ≤ i),
          (weightNum idx : ℝ) * (volume (hitSet ((radiusNum idx : ℝ) / 1000) x y)).toReal
  | [], minIdx, tot, h => by
    simp only [checkEntries, Option.some.injEq] at h
    subst h; simp only [Nat.cast_zero, zero_div]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  | e :: es, minIdx, tot, h => by
    unfold checkEntries at h
    split_ifs at h with hrange
    cases hrec : checkEntries q (e.idx + 1) es with
    | none => rw [hrec] at h; contradiction
    | some rest =>
      rw [hrec] at h; simp only [Option.some.injEq] at h; subst h
      have ih := checkEntries_sound q x y hin es (e.idx + 1) rest hrec
      have he := evalEntry_sound q x y hin e
      set F : ℕ → ℝ := fun idx =>
        (weightNum idx : ℝ) * (volume (hitSet ((radiusNum idx : ℝ) / 1000) x y)).toReal
      have hF0 : ∀ i, 0 ≤ F i := fun i => mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
      have hmem : e.idx ∈ (Finset.range 11).filter (fun i => minIdx ≤ i) := by
        simp [Finset.mem_filter, Finset.mem_range, hrange.1, hrange.2]
      have hsub : insert e.idx ((Finset.range 11).filter (fun i => e.idx + 1 ≤ i)) ⊆
          (Finset.range 11).filter (fun i => minIdx ≤ i) := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hi ⊢
        rcases hi with rfl | ⟨h1, h2⟩
        · exact ⟨hrange.2, hrange.1⟩
        · exact ⟨h1, by omega⟩
      have hnotmem : e.idx ∉ (Finset.range 11).filter (fun i => e.idx + 1 ≤ i) := by
        simp [Finset.mem_filter]
      have hsum : F e.idx + ∑ i ∈ (Finset.range 11).filter (fun i => e.idx + 1 ≤ i), F i ≤
          ∑ i ∈ (Finset.range 11).filter (fun i => minIdx ≤ i), F i := by
        rw [← Finset.sum_insert hnotmem]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hF0 i)
      push_cast; rw [add_div]
      linarith

theorem checkArcLeaf_sound (k : ℕ) (q : Box) (es : List RadEntry) (x y : ℝ)
    (hin : Inside q x y) (hok : checkArcLeaf k q es = true) :
    (boundNum k : ℝ) * (2 * Real.pi) ≤ weightedMeasure x y := by
  unfold checkArcLeaf at hok
  cases hce : checkEntries q 0 es with
  | none => rw [hce] at hok; contradiction
  | some tot =>
    rw [hce] at hok
    have hge : boundNum k * TURN ≤ tot := of_decide_eq_true hok
    have htot := checkEntries_sound q x y hin es 0 tot hce
    have hfilt : (Finset.range 11).filter (fun i => 0 ≤ i) = Finset.range 11 := by
      ext i; simp
    rw [hfilt] at htot
    have hM : (0 : ℝ) < M := by unfold M; positivity
    have hpi_hi : 2 * Real.pi ≤ (TURN : ℝ) / M := by
      have h := Real.pi_lt_d6
      unfold TURN Hhi M; norm_num; linarith
    have hgeR : ((boundNum k : ℝ) * (TURN : ℝ)) / M ≤ (tot : ℝ) / M := by
      have : (boundNum k : ℝ) * (TURN : ℝ) ≤ (tot : ℝ) := by exact_mod_cast hge
      gcongr
    have hb0 : (0 : ℝ) ≤ boundNum k := Nat.cast_nonneg _
    calc (boundNum k : ℝ) * (2 * Real.pi)
        ≤ (boundNum k : ℝ) * ((TURN : ℝ) / M) := by gcongr
      _ = ((boundNum k : ℝ) * (TURN : ℝ)) / M := by ring
      _ ≤ (tot : ℝ) / M := hgeR
      _ ≤ weightedMeasure x y := htot

/-! ## Section 5: Unified 2-Way Adaptive KD-Tree Checker (Binds Drop + Arc Leaves to Root) -/

inductive KDTree where
  | drop
  | arc (es : List RadEntry)
  | splitX (left right : KDTree)
  | splitY (bot top : KDTree)

def checkTree (k : ℕ) (q : Box) : KDTree → Bool
  | .drop => dropBox k q
  | .arc es => checkArcLeaf k q es
  | .splitX l r =>
    let u := (q.a + q.b) / 2
    checkTree k ⟨q.a, u, q.c, q.d⟩ l && checkTree k ⟨u, q.b, q.c, q.d⟩ r
  | .splitY b t =>
    let v := (q.c + q.d) / 2
    checkTree k ⟨q.a, q.b, q.c, v⟩ b && checkTree k ⟨q.a, q.b, v, q.d⟩ t

theorem checkTree_sound (k : ℕ) (t : KDTree) (q : Box)
    (hok : checkTree k q t = true) (x y : ℝ) (hin : Inside q x y) (hdom : RealDomain k x y) :
    (boundNum k : ℝ) * (2 * Real.pi) ≤ weightedMeasure x y := by
  induction t generalizing q with
  | drop =>
    exact False.elim (dropBox_sound k q x y hin (by simpa only [checkTree] using hok) hdom)
  | arc es =>
    exact checkArcLeaf_sound k q es x y hin (by simpa only [checkTree] using hok)
  | splitX l r hl hr =>
    simp only [checkTree, Bool.and_eq_true] at hok
    obtain ⟨ha, hb, hc, hd⟩ := hin
    rcases le_total ((scale : ℝ) * x) (((q.a + q.b) / 2 : ℕ) : ℝ) with hx | hx
    · exact hl _ hok.1 ⟨ha, hx, hc, hd⟩
    · exact hr _ hok.2 ⟨hx, hb, hc, hd⟩
  | splitY b t hb' ht' =>
    simp only [checkTree, Bool.and_eq_true] at hok
    obtain ⟨ha, hb, hc, hd⟩ := hin
    rcases le_total ((scale : ℝ) * y) (((q.c + q.d) / 2 : ℕ) : ℝ) with hy | hy
    · exact hb' _ hok.1 ⟨ha, hb, hc, hy⟩
    · exact ht' _ hok.2 ⟨ha, hb, hy, hd⟩

/-- End-to-end closed theorem: a verified KD-tree proves the real Lebesgue measure bound
    for EVERY real point `(x, y)` in `RealDomain k`. -/
theorem cover_domain (k : ℕ) (t : KDTree) (hok : checkTree k rootBox t = true) :
    ∀ x y : ℝ, RealDomain k x y → (boundNum k : ℝ) * (2 * Real.pi) ≤ weightedMeasure x y :=
  fun x y hdom => checkTree_sound k t rootBox hok x y (domain_in_root k x y hdom) hdom

/-- Compositional block theorem: compile subtrees in separate modules and link at the root! -/
theorem splitX_compose {k : ℕ} {q : Box} {l r : KDTree}
    (hl : checkTree k ⟨q.a, (q.a + q.b) / 2, q.c, q.d⟩ l = true)
    (hr : checkTree k ⟨(q.a + q.b) / 2, q.b, q.c, q.d⟩ r = true) :
    checkTree k q (.splitX l r) = true := by
  simp [checkTree, hl, hr]

theorem splitY_compose {k : ℕ} {q : Box} {b t : KDTree}
    (hb : checkTree k ⟨q.a, q.b, q.c, (q.c + q.d) / 2⟩ b = true)
    (ht : checkTree k ⟨q.a, q.b, (q.c + q.d) / 2, q.d⟩ t = true) :
    checkTree k q (.splitY b t) = true := by
  simp [checkTree, hb, ht]

/-- Updated rebalanced counting contradiction (same exact theorem, 3*154900 + 133300 + 6*67000 = 1000000 > 999999). -/
theorem count_contradiction (A B C : ℝ)
    (ha : 3 * (boundNum 0 : ℝ) ≤ A)
    (hb : (boundNum 1 : ℝ) ≤ B)
    (hc : 6 * (boundNum 2 : ℝ) ≤ C)
    (budget : A + B + C ≤ 999999) : False := by
  unfold boundNum at ha hb hc
  norm_num at ha hb hc
  linarith

end AutoPilot
