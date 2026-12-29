module
public import StableRowsWide
public import StableRowsLinear

@[expose] public section
/-!
## Contact inequalities with a moving container

Both bounds use the same radius correction on the ten wall rows.
The non-overlap constraints do not involve the container radius.
The second estimate also retains the unabsorbed quadratic remainder,
so the bound can be reused at smaller scales.
-/
namespace LocalEleven
open ElevenRoot SquareGrid Quadratic
noncomputable section

variable {t : Vec 26} {h r : ℝ} {ds : Moves}

theorem stable_wide (he : Enclosed t) (hc : Contacts t) (g : Within ds)
    (hh : Height h) (hp : Packing (moved t h ds) 1 r) (hr : t 25 ≤ r) :
    ∀ i : Fin 33, -(wideFee:ℝ)*size ds -
      (if i.val < 10 then 20000000000*(r^2-(t 25)^2) else 0) ≤ W.gap (vecMove ds) i :=
  Deviation.wide ⟨he,hc,g,hh,hp,hr⟩

theorem stable_raw (he : Enclosed t) (hc : Contacts t) (g : Within ds)
    (hh : Height h) (hp : Packing (moved t h ds) 1 r) (hr : t 25 ≤ r)
    (lim : size ds ≤ 1/10000) :
    ∀ i : Fin 33, -(400000000000*(size ds)^2 + 6*size ds) -
      (if i.val < 10 then 20000000000*(r^2-(t 25)^2) else 0) ≤ Cone.dot (A i) (vecMove ds) :=
  Deviation.raw ⟨he,hc,g,hh,hp,hr⟩ lim

theorem stable_fine_sharp (he : Enclosed t) (hc : Contacts t) (g : Within ds)
    (hh : Height h) (hp : Packing (moved t h ds) 1 r) (hr : t 25 ≤ r)
    (lim : size ds ≤ 1/100000) :
    ∀ i : Fin 33, -(4000006:ℝ)*size ds -
      (if i.val < 10 then 20000000000*(r^2-(t 25)^2) else 0) ≤ Cone.dot (A i) (vecMove ds) := by
  intro i
  refine le_trans (sub_le_sub ?_ le_rfl) (stable_raw he hc g hh hp hr
    (lim.trans (by norm_num)) i)
  have hm : 0 ≤ size ds := dist_nonneg
  linarith only [mul_le_mul_of_nonneg_left lim hm]

theorem stable_fine (he : Enclosed t) (hc : Contacts t) (g : Within ds)
    (hh : Height h) (hp : Packing (moved t h ds) 1 r) (hr : t 25 ≤ r)
    (lim : size ds ≤ 1/100000) :
    ∀ i : Fin 33, -(5000001:ℝ)*size ds -
      (if i.val < 10 then 20000000000*(r^2-(t 25)^2) else 0) ≤ Cone.dot (A i) (vecMove ds) := by
  intro i
  refine le_trans (sub_le_sub ?_ le_rfl) (stable_fine_sharp he hc g hh hp hr lim i)
  linarith only [show 0 ≤ size ds from dist_nonneg]

end
end LocalEleven
