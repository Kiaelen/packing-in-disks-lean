module
public import ElevenDistinctCenter
@[expose] public section

/-!
# The slider height is a complete parameter on the classified family

Equality of open squares determines their geometric centers. Consequently
the sum of squared distances of all centers to the origin is invariant
under the allowed orthogonal maps and permutations. In this family only
one summand varies, and the slider stays strictly below the horizontal axis.
-/
namespace ElevenRoot
open Quadratic SquareGrid
noncomputable section
set_option maxHeartbeats 170000

private theorem remaining {n : ℕ} (a b : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (j : Fin n) (e : ∀ i, a (σ i) = b i) (h : ∀ i, i ≠ j → a i = b i) :
    a j = b j := by
  have s : ∑ i, (a i - b i) = 0 := by
    rw [Finset.sum_sub_distrib,← Equiv.sum_comp σ a]
    exact sub_eq_zero.mpr (Finset.sum_congr rfl fun i _ => e i)
  have r : ∑ i, (a i - b i) = a j - b j :=
    Finset.sum_eq_single j (fun i _ hi => sub_eq_zero.mpr (h i hi))
      (fun hn => (hn (Finset.mem_univ j)).elim)
  exact sub_eq_zero.mp (r.symm.trans s)

private def moment (p : Tile) : ℝ := Twelve.norm2 (tileMid p)

private theorem static_site (t : Vec 26) (h k : ℝ) (i : Fin 11) (hi : i ≠ 6) :
    board t h i = board t k i := by
  fin_cases i <;> simp [board] at hi ⊢

private theorem signed_height {x h k : ℝ} (a : h+k < 0)
    (e : x^2 + h^2 = x^2 + k^2) : h = k := by
  have b : (h-k)*(h+k) = 0 := by linarith only [e]
  exact sub_eq_zero.mp ((mul_eq_zero.mp b).resolve_right a.ne)

/-- Distinct permitted heights give distinct classes modulo the full disk
symmetry group and arbitrary relabellings of the squares. -/
theorem distinct_heights {t : Vec 26} (he : Enclosed t) (hc : Contacts t)
    {h k : ℝ} (hh : Moving t h) (hk : Moving t k)
    (hs : Congruent (layout t h) (layout t k)) : h = k := by
  obtain ⟨α,b,σ,e⟩ := hs
  have eq (i) : moment (board t h (σ i)) = moment (board t k i) :=
    tileMid_radius (p:=board t h (σ i)) (q:=board t k i) (α:=α) (b:=b)
      (units hc h (σ i)) (e i)
  have hn : h+k < 0 := by linarith only [hh.2,hk.2,(top_range he).2]
  have h₆ := remaining (moment ∘ board t h) (moment ∘ board t k) σ 6 eq
    (fun i hi => congrArg moment (static_site t h k i hi))
  apply signed_height (x:=t 12) hn
  simp [moment,tileMid,Twelve.norm2,board] at h₆
  exact congrArg ((t 12)^2 + ·) h₆

end
end ElevenRoot
