module
public import ElevenTransport
public import DiskTwelveTheorem

@[expose] public section
/-!
# Exact capacity throughout the interval up to the twelve-square threshold

The upper bound on the number of squares uses the independent twelve-square
lower bound. It does not require a lower bound on the eleven-square radius.
-/
namespace ElevenRoot
open Real SquareGrid Quadratic
noncomputable section
set_option maxHeartbeats 1000000

theorem eleven_capacity {t : Vec 26} (he : Enclosed t) (hc : Contacts t) {r : ℝ}
    (hl : t 25 ≤ r) (hu : r < √5) :
    IsGreatest {n : ℕ | UnitFeasible n r} 11 := by
  have hp := family he hc (h:=bottom t) ⟨le_rfl,(moving_nontrivial he).le⟩
  constructor
  · exact ⟨layout t (bottom t),hp.1.trans hl,hp.2.1,
      fun i z hz => (hp.2.2.1 i z hz).trans (pow_le_pow_left₀ hp.1 hl 2),hp.2.2.2⟩
  · rintro n ⟨f,hf⟩
    by_contra! hh
    let e : Fin 12 → Fin n := Fin.castLE hh
    have hinj : Function.Injective e := Fin.castLE_injective _
    choose Q hQ using fun i => asPose_onto (f (e i)) (hf.2.1 _)
    have hp' : Packing (asPose ∘ Q) 1 r := by
      have eq : asPose ∘ Q = f ∘ e := funext hQ
      rw [eq]
      exact ⟨hf.1,fun i => hf.2.1 _,fun i => hf.2.2.1 _,
        fun i j ij => hf.2.2.2 _ _ (hinj.ne ij)⟩
    have hs : 5 ≤ r^2 := Twelve.least_squared.2 ⟨Q,((asPose_packed Q r).mp hp').2⟩
    exact (not_lt.mpr hs) (by nlinarith only [hu,hf.1,sq_sqrt (by norm_num : (0:ℝ) ≤ 5)])

theorem capacity_at_root {t : Vec 26} (he : Enclosed t) (hc : Contacts t) :
    IsGreatest {n : ℕ | UnitFeasible n (t 25)} 11 := by
  apply eleven_capacity he hc le_rfl
  exact lt_of_lt_of_le (radius_bounds he).2 (by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num)

theorem feasible_interval :
    ∀ r : ℝ, 2.213866846133286448840042886874505350034675067281832371153616 ≤ r →
      r < √5 → IsGreatest {n : ℕ | UnitFeasible n r} 11 := by
  obtain ⟨t,⟨he,hc⟩,_⟩ := contacts_unique
  intro r hr hu
  exact eleven_capacity he hc ((radius_bounds he).2.le.trans hr) hu

end
end ElevenRoot
