module
public import StableFineCone
public import SliderStability
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
## Quantitative stability after contraction

Write D = (r²−R²)/(2R). Because 2R ≤ 4.428, if the norm exceeded
200.99 D, the additional cost on the ten wall rows would be at most
440625000 times the norm. The integer certificates preclude this.
The frame angle is chosen in (−π/2,π/2) using the positive cosine.
-/
namespace LocalEleven
open ElevenRoot SquareGrid Quadratic
noncomputable section
set_option maxHeartbeats 2000000

variable {t : Vec 26} {h r : ℝ} {ds : Moves}

theorem stable_size (he : Enclosed t) (hc : Contacts t) (g : Within ds)
    (hh : Height h) (hp : Packing (moved t h ds) 1 r) (hr : t 25 ≤ r)
    (lim : size ds ≤ 1/100000) :
    size ds ≤ 200.99*((r^2-(t 25)^2)/(2*t 25)) := by
  let D := (r^2-(t 25)^2)/(2*t 25)
  have hR : 0 < t 25 := by linarith only [radius_bounds he]
  have hD : 0 ≤ D := div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hR.le hr 2))
    (by positivity)
  have hQ : r^2-(t 25)^2 ≤ 4.428*D := by
    calc
      _ = 2*t 25*D := (mul_div_cancel₀ _ (by positivity : 2*t 25 ≠ 0)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [radius_bounds he]) hD
  change size ds ≤ 200.99*D
  by_contra! high
  apply Fine.collapse (x:=vecMove ds) (show 0 < size ds by linarith only [hD,high])
  intro i
  change -(Fine.charge i:ℝ)*size ds ≤ _
  have hi := stable_fine_sharp he hc g hh hp hr lim i
  unfold Fine.charge
  by_cases wall : i.val < 10
  · rw [ite_eq_left wall] at hi
    rw [ite_eq_left wall, Int.cast_ofNat]
    linarith only [hQ,hD,high,hi]
  · rw [ite_eq_right wall,sub_zero] at hi
    rw [ite_eq_right wall,Int.cast_ofNat]
    exact hi

private theorem motion_angle {d : Motion} {D m : ℝ}
    (hd : d.Small m) (lim : m ≤ 1/100000) (h : m ≤ 200.99*D) :
    ∃ α : ℝ, |α| ≤ 201*D ∧ d.c = Real.cos α ∧ d.s = Real.sin α := by
  have hm := hd.nonneg
  have hD : 0 ≤ D := by linarith only [hm,h]
  have hc : 0.99999 ≤ d.c := by nlinarith only [hm,lim,(abs_le.mp hd.co).1]
  have hp : 0 < d.c := by linarith only [hc]
  have hy : 1 + (d.s/d.c)^2 = (1/d.c)^2 := by
    field_simp
    linarith only [hd.valid.1]
  have hy' : Real.sqrt (1 + (d.s/d.c)^2) = 1/d.c := by
    rw [hy,Real.sqrt_sq (by positivity)]
  refine ⟨Real.arctan (d.s/d.c),?_,?_,?_⟩
  · apply Real.abs_arctan_le_abs.trans
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    linarith only [h,hd.spin,hD,mul_le_mul_of_nonneg_left hc hD]
  · rw [Real.cos_arctan,hy']
    field_simp
  · rw [Real.sin_arctan,hy']
    field_simp

private theorem stable_constants (he : Enclosed t) (hc : Contacts t) (g : Within ds)
    (hh : Height h) (hp : Packing (moved t h ds) 1 r) (hr : t 25 ≤ r)
    (lim : size ds ≤ 1/100000) {C L : ℝ} (hC : 201 ≤ C) (hL : 402 ≤ L) :
    let D := (r^2-(t 25)^2)/(2*t 25)
    (∀ i, |(ds i).dx| ≤ C*D ∧ |(ds i).dy| ≤ C*D ∧
      ∃ α : ℝ, |α| ≤ C*D ∧ (ds i).c = Real.cos α ∧ (ds i).s = Real.sin α) ∧
    bottom t - L*D ≤ h ∧ h ≤ top t + L*D := by
  intro D
  have hctl := control g.valid g.height g.axis (lim.trans (by norm_num : (1:ℝ)/100000 ≤ 1/10000))
  have hsize : size ds ≤ 200.99*D := stable_size he hc g hh hp hr lim
  have hD : 0 ≤ D := by linarith only [hsize,(hctl 0).nonneg]
  constructor
  · intro i
    have ha := mul_le_mul_of_nonneg_right hC hD
    have hb : size ds ≤ C*D := by linarith only [hsize,hD,ha]
    obtain ⟨α,hw,hu,hv⟩ := motion_angle (hctl i) lim hsize
    exact ⟨(hctl i).x.trans hb,(hctl i).y.trans hb,α,hw.trans ha,hu,hv⟩
  · have hs := slider_deviation_strong he g hh hp (size ds) hctl
    constructor <;> linarith only [hs,hsize,hD,mul_le_mul_of_nonneg_right hL hD]

theorem local_stability_strong (he : Enclosed t) (hc : Contacts t) (g : Within ds)
    (hh : Height h) (hp : Packing (moved t h ds) 1 r) (hr : t 25 ≤ r)
    (lim : size ds ≤ 1/100000) :
    let D := (r^2-(t 25)^2)/(2*t 25)
    (∀ i, |(ds i).dx| ≤ 201*D ∧ |(ds i).dy| ≤ 201*D ∧
      ∃ α : ℝ, |α| ≤ 201*D ∧ (ds i).c = Real.cos α ∧ (ds i).s = Real.sin α) ∧
    bottom t - 402*D ≤ h ∧ h ≤ top t + 402*D :=
  stable_constants he hc g hh hp hr lim le_rfl le_rfl

theorem local_stability (he : Enclosed t) (hc : Contacts t) (g : Within ds)
    (hh : Height h) (hp : Packing (moved t h ds) 1 r) (hr : t 25 ≤ r)
    (lim : size ds ≤ 1/100000) :
    let D := (r^2-(t 25)^2)/(2*t 25)
    (∀ i, |(ds i).dx| ≤ 384*D ∧ |(ds i).dy| ≤ 384*D ∧
      ∃ α : ℝ, |α| ≤ 384*D ∧ (ds i).c = Real.cos α ∧ (ds i).s = Real.sin α) ∧
    bottom t - 960*D ≤ h ∧ h ≤ top t + 960*D :=
  stable_constants he hc g hh hp hr lim (by norm_num) (by norm_num)

end
end LocalEleven
