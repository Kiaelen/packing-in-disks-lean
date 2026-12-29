module

public import ElevenArcCompare

@[expose] public section

/-! ## A common outer arc and the direction of the square center -/
namespace ElevenOuter
open Real
noncomputable section

theorem hi_le (x y : ℝ) : hi x y ≤ π/2 :=
  (min_le_of_right_le (min_le_of_left_le (arcsin_le_pi_div_two _)))

/-- In the negative half of the distinguished arc a possible
far vertical cut is on the upper side. The exact tangent case is
separate since it does not enter the explicit third cut. -/
private theorem far_left {x y t : ℝ} (hxy : |y| ≤ x) (hn : 1 ≤ x^2+y^2)
    (ht : t ≤ 0) (ht' : -(π/2) < t) (hu : t < hi x y)
    (hy : |r*sin t-y| < 1/2) : r*cos t < x+1/2 := by
  rcases lt_or_ge r (x+1/2) with hx | hx
  · exact (mul_le_of_le_one_right r_pos.le (cos_le_one _)).trans_lt hx
  have hyl := y_large hxy hn hx
  have hsin := mul_nonpos_of_nonneg_of_nonpos r_pos.le
    (sin_nonpos_of_nonpos_of_neg_pi_le ht (by linarith [pi_pos]))
  have hy' : y < 0 := by
    by_contra! h
    rw [abs_of_nonneg h] at hyl
    linarith only [hsin,hyl,(abs_lt.mp hy).1]
  have ht₀ : t < 0 := by
    by_contra! h
    rw [le_antisymm ht h,sin_zero] at hy
    rw [abs_of_neg hy'] at hyl
    linarith only [hyl,(abs_lt.mp hy).2]
  have he : arccos ((x+1/2)/r) < -t := by
    rcases lt_or_eq_of_le hx with h | h
    · rw [hi,lt_min_iff,lt_min_iff,ite_eq_left (And.intro hy' h)] at hu
      exact lt_neg.mp hu.2.2
    · rw [h,div_self r_pos.ne',arccos_one]
      exact neg_pos.mpr ht₀
  rw [below_far (neg_pos.mpr ht₀) (by linarith),cos_neg] at he
  exact he

theorem arc_interior {x y t : ℝ} (hxy : |y| ≤ x) (hn : 1 ≤ x^2+y^2)
    (hl : lo x y < t) (hu : t < hi x y) :
    |r*cos t-x| < 1/2 ∧ |r*sin t-y| < 1/2 := by
  have hl' : -t < hi x (-y) := by rw [lo] at hl; linarith
  have h₁ : t < π/2 := hu.trans_le (hi_le _ _)
  have h₂ : -t < π/2 := hl'.trans_le (hi_le _ _)
  have ht : |t| < π/2 := abs_lt.mpr ⟨by linarith,h₁⟩
  have hx : x-1/2 < r*cos t := by
    rw [←above_near ht,abs_lt]
    exact ⟨by linarith only [(lt_min_iff.mp hl').1],(lt_min_iff.mp hu).1⟩
  have hy : |r*sin t-y| < 1/2 := by
    have hp := (sin_upper (by linarith) h₁).mp (lt_min_iff.mp (lt_min_iff.mp hu).2).1
    have hm := (sin_upper (by linarith) h₂).mp (lt_min_iff.mp (lt_min_iff.mp hl').2).1
    rw [sin_neg] at hm
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have hx' : r*cos t < x+1/2 := by
    rcases le_total t 0 with h | h
    · exact far_left hxy hn h (by linarith) hu hy
    · have he := far_left (y := -y) (by rwa [abs_neg]) (by rwa [neg_sq]) (neg_nonpos.mpr h)
        (by linarith) hl' (by rwa [sin_neg,mul_neg,neg_sub_neg,abs_sub_comm])
      rwa [cos_neg] at he
  exact ⟨abs_lt.mpr ⟨by linarith,by linarith⟩,hy⟩

theorem arc_strong {x y : ℝ} (hxy : |y| ≤ x) (hn : 1 ≤ x^2+y^2)
    (hw : (x+1/2)^2+(|y|+1/2)^2 ≤ (1107/500)^2) :
    40730*π/(1024*180) ≤ hi x y - lo x y ∧ lo x y < beta x y ∧ beta x y < hi x y ∧
    (∀ t : ℝ, lo x y < t → t < hi x y →
      |r*cos t-x| < 1/2 ∧ |r*sin t-y| < 1/2) := by
  refine ⟨width_strong hxy hn hw,?_,?_,fun _ => arc_interior hxy hn⟩
  · have h := one_sided (x:=x) (y:= -y) (by rwa [abs_neg]) (by rwa [neg_sq]) (by rwa [abs_neg])
    rw [beta_neg] at h
    rw [lo]
    linarith only [h,pi_pos]
  · linarith only [one_sided hxy hn hw,pi_pos]

theorem arc {x y : ℝ} (hxy : |y| ≤ x) (hn : 1 ≤ x^2+y^2)
    (hw : (x+1/2)^2+(|y|+1/2)^2 ≤ (1107/500)^2) :
    width ≤ hi x y - lo x y ∧ lo x y < beta x y ∧ beta x y < hi x y ∧
    (∀ t : ℝ, lo x y < t → t < hi x y →
      |r*cos t-x| < 1/2 ∧ |r*sin t-y| < 1/2) := by
  have h := arc_strong hxy hn hw
  exact ⟨(show width ≤ 40730*π/(1024*180) by unfold width; linarith [pi_pos]).trans h.1,h.2⟩

theorem arc_closed {x y : ℝ} (hxy : |y| ≤ x) (hn : 1 ≤ x^2+y^2)
    (hw : (x+1/2)^2+(|y|+1/2)^2 ≤ (1107/500)^2) (t : ℝ)
    (hl : lo x y ≤ t) (hu : t ≤ hi x y) :
    |r*cos t-x| ≤ 1/2 ∧ |r*sin t-y| ≤ 1/2 := by
  have hc : IsClosed {z : ℝ | |r*cos z-x| ≤ 1/2 ∧ |r*sin z-y| ≤ 1/2} :=
    (isClosed_le (f := fun z => |r*cos z-x|) (by fun_prop) (continuous_const (y := (1:ℝ)/2))).inter
      (isClosed_le (f := fun z => |r*sin z-y|) (by fun_prop) (continuous_const (y := (1:ℝ)/2)))
  have he := arc hxy hn hw
  have hs : Set.Ioo (lo x y) (hi x y) ⊆
      {z : ℝ | |r*cos z-x| ≤ 1/2 ∧ |r*sin z-y| ≤ 1/2} := by
    intro z hz
    have h := arc_interior hxy hn hz.1 hz.2
    exact ⟨h.1.le,h.2.le⟩
  exact closure_minimal hs hc (show t ∈ closure (Set.Ioo (lo x y) (hi x y)) by
    rw [closure_Ioo (ne_of_lt (he.2.1.trans he.2.2.1))]
    exact ⟨hl,hu⟩)

end
end ElevenOuter
