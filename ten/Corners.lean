module

public import TenTurn
public import TenMeasure

@[expose] public section
/-!
# Two short chords control all remaining tilts

At horizontal displacement 1/5 from a tilted square's center, its
vertical chord has length strictly greater than one. The same holds
after interchanging axes. This removes the need to formalize a general
separating-axis theorem in the classification step.
-/
namespace Twelve.TenClass
noncomputable section
open Real Rigid Filter Topology TenMeasure
set_option maxHeartbeats 1200000

theorem distance {n : ℕ} {s : ℝ} {Q : Fin n → Square} (P : Packing Q s)
    {i j : Fin n} (hij : i ≠ j) :
    1 ≤ norm2 (center (Q i) - center (Q j)) := by
  by_contra! h
  let u := center (Q i)
  let v := center (Q j)
  let m : Point := ((u.1 + v.1)/2, (u.2 + v.2)/2)
  have hm : norm2 (m - u) < 1/4 ∧ norm2 (m - v) < 1/4 := by
    change norm2 (u - v) < 1 at h
    simp only [m, norm2, Prod.fst_sub, Prod.snd_sub] at h ⊢
    constructor <;> linarith
  exact P.2 i j hij m (inscribed_ball _ _ hm.1) (inscribed_ball _ _ hm.2)

theorem avoid {n : ℕ} {s : ℝ} {Q : Fin n → Square} (P : Packing Q s)
    {i j : Fin n} (hij : i ≠ j) {p : Point} (hi : (Q i).closed p) :
    ¬ (Q j).inside p := by
  intro hj
  let q := Q i
  let r := Q j
  let u := frame q.θ p
  let z := fun t : ℝ => frame (-q.θ) (q.a + (1-t)*(u.1-q.a), q.b + (1-t)*(u.2-q.b))
  have z0 : z 0 = p := by
    simp only [z, sub_zero, one_mul, add_sub_cancel, u]
    simpa using frame_inv (-q.θ) p
  have x : ∀ᶠ t in 𝓝 (0:ℝ), |(frame r.θ (z t)).1 - r.a| < 1/2 := by
    apply ContinuousAt.eventually_lt (f := fun t => |(frame r.θ (z t)).1 - r.a|)
      (g := fun _ => 1/2) _ continuousAt_const
    · rw [z0]
      exact hj.1
    · simp only [z, frame]
      fun_prop
  have y : ∀ᶠ t in 𝓝 (0:ℝ), |(frame r.θ (z t)).2 - r.b| < 1/2 := by
    apply ContinuousAt.eventually_lt (f := fun t => |(frame r.θ (z t)).2 - r.b|)
      (g := fun _ => 1/2) _ continuousAt_const
    · rw [z0]
      exact hj.2
    · simp only [z, frame]
      fun_prop
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,ht',hz⟩ := (hpos.and (((eventually_lt_nhds zero_lt_one).and
    (x.and y)).filter_mono nhdsWithin_le_nhds)).exists
  apply P.2 i j hij (z t) _ hz
  change q.inside (z t)
  simp only [Square.inside, z, frame_inv]
  exact ⟨shrink_coordinate _ _ _ hi.1 ht ht', shrink_coordinate _ _ _ hi.2 ht ht'⟩




private lemma opposite (z a u v : ℝ) (ha : |a| < 1) (hz : |z| < 1/2)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (e : u+v = 1)
    (h₁ : 1/2 ≤ |z + u*a|) (h₂ : 1/2 ≤ |z - v*a|) : False := by
  have d : u*a + v*a = a := by rw [← add_mul, e, one_mul]
  have ⟨ha₁,ha₂⟩ := abs_lt.mp ha
  have ⟨hz₁,hz₂⟩ := abs_lt.mp hz
  rcases le_total 0 a with h|h
  · have h₃ := mul_nonneg hu h
    have h₄ := mul_nonneg hv h
    rcases le_abs.mp h₁ with p|p <;> rcases le_abs.mp h₂ with q|q <;> linarith
  · have h₃ := mul_nonpos_of_nonneg_of_nonpos hu h
    have h₄ := mul_nonpos_of_nonneg_of_nonpos hv h
    rcases le_abs.mp h₁ with p|p <;> rcases le_abs.mp h₂ with q|q <;> linarith

private lemma mixed {c s u v : ℝ} (eq : c^2+s^2=1) (e : u+v=1)
    (a : 1/2 ≤ 1/5*|c|+u*|s|) (b : 1/2 ≤ 1/5*|s|+v*|c|) : False := by
  have he : |c|^2+|s|^2=1 := by rwa [sq_abs,sq_abs]
  have k : (|c|+|s|)^2 ≤ 2 := by nlinarith [sq_nonneg (|c|-|s|)]
  have hi : |c|+|s| < 142/100 := by nlinarith
  have lo : 0 ≤ |c|+|s| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hcs : 1/2*(|c|+|s|) ≤ 1/5+|c| * |s| := by
    linear_combination |c| * a + |s| * b + (1/5)*he + |c| * |s| * e
  nlinarith [mul_nonneg lo (sub_nonneg.mpr hi.le)]

/-- Two points exactly one unit apart on the indicated line cannot
both be outside the open tilted square when they straddle the center. -/
theorem chord (c s d u v : ℝ) (hc : |c| < 1) (hs : |s| < 1)
    (eq : c^2+s^2 = 1) (hd : |d| = 1/5) (hu : 0 ≤ u) (hv : 0 ≤ v) (e : u+v=1)
    (p : ¬ (|d*c+u*s| < 1/2 ∧ |u*c-d*s| < 1/2))
    (q : ¬ (|d*c+(-v)*s| < 1/2 ∧ |(-v)*c-d*s| < 1/2)) : False := by
  have h₁ : |d*c| < 1/2 := by rw [abs_mul,hd]; linarith
  have h₂ : |-(d*s)| < 1/2 := by rw [abs_neg,abs_mul,hd]; linarith
  have ax := abs_add_le (d*c) (u*s)
  have ay := abs_sub (u*c) (d*s)
  have bx := abs_sub (d*c) (v*s)
  have by' := abs_add_le (v*c) (d*s)
  simp only [abs_mul,hd,abs_of_nonneg hu,abs_of_nonneg hv] at ax ay bx by'
  rw [neg_mul,neg_mul,← sub_eq_add_neg,sub_eq_add_neg (-(v*c)),← neg_add,abs_neg] at q
  rw [not_and_or,not_lt,not_lt] at p q
  rcases p with p|p <;> rcases q with q|q
  · exact opposite _ _ _ _ hs h₁ hu hv e p q
  · exact mixed eq e (p.trans ax) (by linarith)
  · exact mixed eq (show v+u=1 by linarith) (q.trans bx) (by linarith)
  · apply opposite _ _ _ _ hc h₂ hu hv e
    · rwa [neg_add_eq_sub]
    · rwa [sub_eq_add_neg,← neg_add,abs_neg,add_comm]

end
end Twelve.TenClass
