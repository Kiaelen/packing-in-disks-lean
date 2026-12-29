module

public import TenNode

@[expose] public section

/-!
# A common angular marker for each outer square

The already proved endpoint comparisons yield open subarcs in the
actual square. A closed version follows by taking closures.
-/
namespace Twelve.TenArc
open Real Ten Rigid
noncomputable section

def Marks (q : Square) (t : ℝ) : Prop := ∀ z : ℝ, |z-t| < π/8 → q.inside (ray r z)

theorem mark_sep {q q' : Square} {t t' : ℝ} (h : ∀ p, q.inside p → ¬q'.inside p)
    (ht : Marks q t) (ht' : Marks q' t') : π/4 ≤ |t-t'| := by
  by_contra! he
  rw [abs_lt] at he
  apply h (ray r ((t+t')/2))
  · exact ht _ (abs_lt.mpr ⟨by linarith [he.1],by linarith [he.2]⟩)
  · exact ht' _ (abs_lt.mpr ⟨by linarith [he.1],by linarith [he.2]⟩)

theorem mark_shift {q : Square} {t : ℝ} (ht : Marks q t) (k : ℤ) :
    Marks q (t+k*(2*π)) := by
  intro z hz
  have hg := ht (z-k*(2*π)) (by rw [show z-k*(2*π)-t = z-(t+k*(2*π)) by ring]; exact hz)
  simpa only [ray,sin_sub_int_mul_two_pi,cos_sub_int_mul_two_pi] using hg

theorem mark_closed {q : Square} {t : ℝ} (ht : Marks q t) (z : ℝ) (hz : |z-t| ≤ π/8) :
    q.closed (ray r z) := by
  have hc : IsClosed {w : ℝ | q.closed (ray r w)} := by
    unfold Square.closed ray frame
    exact (isClosed_le (f := fun w => |r * cos w * cos q.θ + r * sin w * sin q.θ - q.a|)
      (by fun_prop) (continuous_const (y := (1:ℝ)/2))).inter
      (isClosed_le (f := fun w => |r * sin w * cos q.θ - r * cos w * sin q.θ - q.b|)
      (by fun_prop) (continuous_const (y := (1:ℝ)/2)))
  have hh : Set.Ioo (t-π/8) (t+π/8) ⊆ {w : ℝ | q.closed (ray r w)} := by
    intro w hw
    obtain ⟨hw₁,hw₂⟩ := hw
    obtain ⟨hi,hj⟩ := ht w (abs_lt.mpr ⟨by linarith,by linarith⟩)
    exact ⟨hi.le,hj.le⟩
  have hg := closure_minimal hh hc
  rw [closure_Ioo (by linarith [pi_pos])] at hg
  rw [abs_le] at hz
  exact hg (show z ∈ Set.Icc _ _ from ⟨by linarith [hz.1],by linarith [hz.2]⟩)

private theorem sin_lt_of_lt_S {t a : ℝ} (hl : -(π/2) ≤ t) (hu : t < π/2) (h : t < S a) :
    r * sin t < a := by
  rw [S, lt_arcsin_iff_sin_lt' ⟨hl,hu⟩,lt_div_iff₀ r_pos,mul_comm] at h
  exact h

private theorem lt_sin_of_S_lt {t a : ℝ} (hl : -(π/2) < t) (hu : t ≤ π/2) (h : S a < t) :
    a < r * sin t := by
  rw [S, arcsin_lt_iff_lt_sin' ⟨hl,hu⟩,div_lt_iff₀ r_pos,mul_comm] at h
  exact h

theorem interval_open {x y t : ℝ} (d : Domain x y) (hl : lo x y < t) (hu : t < hi x y) :
    |r*cos t - x| < 1/2 ∧ |r*sin t - y| < 1/2 := by
  have hx := d.hx
  have hy := d.hy
  have hb : S (y-1/2) < t := by
    unfold lo at hl
    split at hl
    · exact hl
    · exact lt_of_le_of_lt (le_max_right _ _) hl
  obtain ⟨ha,hb'⟩ := lt_min_iff.mp hu
  have ht₁ : -(π/2) < t := (arcsin_mem_Icc _).1.trans_lt hb
  have ht₂ := hb'.trans_le (S_max _)
  have hyl := lt_sin_of_S_lt ht₁ ht₂.le hb
  have hyu := sin_lt_of_lt_S ht₁.le ht₂ hb'
  have hxu : r*cos t < x+1/2 := by
    rcases lt_or_ge r (x+1/2) with h|h
    · exact lt_of_le_of_lt (mul_le_of_le_one_right r_pos.le (cos_le_one _)) h
    · have ht : 0 < t := by
        have hx' : x < 80657/100000 := by linarith [r_approx.2]
        have hd := d.hn.resolve_right (not_le.mpr hx')
        have hsq := pow_le_pow_left₀ (u_pos.le.trans hx) hx'.le 2
        exact lt_of_le_of_lt (S_nonneg (by nlinarith : 0 ≤ y-1/2)) hb
      have he : π/2 - t < S (x+1/2) := by
        unfold lo at hl
        split at hl
        · next hr => rw [S_saturated hr]; linarith
        · have hh := (max_lt_iff.mp hl).1
          linarith
      have hg := sin_lt_of_lt_S (by linarith [pi_pos]) (by linarith) he
      rwa [sin_pi_div_two_sub] at hg
  have hxl : x-1/2 < r*cos t := by
    have ht : S (x-1/2) < π/2 - |t| := by
      rcases le_total 0 t with h|h
      · rw [abs_of_nonneg h]
        linarith
      · have hh : y-1/2 ≤ 0 := by
          by_contra! hh
          exact (not_le.mpr ((S_nonneg hh.le).trans_lt hb)) h
        have hsm := first_sum (x-1/2) (-(y-1/2)) (by linarith [u_bounds.2.1]) (by linarith) (by
          have ha' : (x-1/2)^2 ≤ (11/10:ℝ)^2 :=
            pow_le_pow_left₀ (by linarith [u_bounds.2.1]) (by linarith [d.hup]) _
          have hb0 : (-(y-1/2))^2 ≤ (1/2:ℝ)^2 :=
            pow_le_pow_left₀ (by linarith) (by linarith) _
          linarith [r_sq,u_bounds.2.1])
        rw [S_neg] at hsm
        rw [abs_of_nonpos h]
        linarith
    have hg := lt_sin_of_S_lt (by linarith [abs_lt.mpr ⟨ht₁,ht₂⟩,pi_pos])
      (by linarith [abs_nonneg t]) ht
    rwa [sin_pi_div_two_sub,cos_abs] at hg
  rw [abs_lt,abs_lt]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem has_mark_non_narrow (q : Square) (hw : q.far ≤ 9/2)
    (hn : 1 ≤ q.a^2+q.b^2 ∨ 80657/100000 ≤ max |q.a| |q.b|) : ∃ t, Marks q t := by
  let x := max |q.a| |q.b|
  let y := min |q.a| |q.b|
  have d : Domain x y := canonical_domain q hw hn
  obtain ⟨α,ha,hc⟩ := first_quadrant q
  have hg : center (turn α q) = (x,y) ∨ center (turn α q) = (y,x) := by
    unfold x y
    rcases le_total |q.a| |q.b| with h|h
    · rw [max_eq_right h,min_eq_left h]
      exact hc.symm
    · rw [max_eq_left h,min_eq_right h]
      exact hc
  let t := (lo x y + hi x y)/2
  have hg' := (interval d).1
  have hit (v : ℝ) (h : |v-t| < π/8) :
      |r*cos v-x| < 1/2 ∧ |r*sin v-y| < 1/2 := by
    rw [abs_lt] at h
    unfold t at h
    exact interval_open d (by linarith [h.1]) (by linarith [h.2])
  rcases hg with h|h
  · refine ⟨t+α,?_⟩
    intro z hz
    rw [← turn_ray α,aligned_inside ha,h]
    exact hit (z-α) (by rwa [show z-α-t = z-(t+α) by ring])
  · refine ⟨π/2-t+α,?_⟩
    intro z hz
    rw [← turn_ray α,aligned_inside ha,h]
    have h' := hit (π/2-(z-α)) (by rwa [show π/2-(z-α)-t = -(z-(π/2-t+α)) by ring,abs_neg])
    rw [cos_pi_div_two_sub,sin_pi_div_two_sub] at h'
    exact h'.symm

theorem has_mark (q : Square) (hw : q.far ≤ 9/2) (ho : 1 ≤ q.a^2+q.b^2) :
    ∃ t, Marks q t := has_mark_non_narrow q hw (.inl ho)

end
end Twelve.TenArc
