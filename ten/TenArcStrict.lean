module

public import TenArc

@[expose] public section

/-!
# A second test circle excludes packings in a smaller disk

The axial and inner diagonal equality cases of the first test both
occupy strictly more than π/4 radians on the circle of radius 1.29.
This avoids an alternation or rigidity argument for the radius bound.
-/
namespace Twelve.TenArc
open Real Ten
noncomputable section

private theorem trig_eighth :
    1/4 < (129/100)*sin (π/8) ∧ (129/100)*sin (π/8) < 1/2 ∧
    11/10 < (129/100)*cos (π/8) ∧ (129/100)*cos (π/8) < 6/5 := by
  have hs : sin (π/8)^2 = (1-u)/2 := by
    have h : 0 ≤ (2:ℝ)-√2 := by nlinarith [sqrt_nonneg (2:ℝ),sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    rw [sin_pi_div_eight,div_pow,sq_sqrt h]
    unfold u
    ring
  have hc : cos (π/8)^2 = (1+u)/2 := by
    linarith [sin_sq_add_cos_sq (π/8)]
  have hs' : 0 ≤ sin (π/8) := sin_nonneg_of_nonneg_of_le_pi
    (by linarith [pi_pos]) (by linarith [pi_pos])
  have hc' : 0 ≤ cos (π/8) := cos_nonneg_of_mem_Icc
    ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  obtain ⟨hl,hu⟩ := u_approx
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith

private theorem width_eighth (a : ℝ) :
    (width (129/100) a < π/8 ↔ a < (129/100)*sin (π/8)) ∧
    (π/8 < width (129/100) a ↔ (129/100)*sin (π/8) < a) := by
  have h : π/8 ∈ Set.Ioo (0:ℝ) (π/2) := ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  exact ⟨width_lt (by norm_num) h a,lt_width (by norm_num) h a⟩

private theorem width_three_eighths (a : ℝ) :
    (width (129/100) a < 3*π/8 ↔ a < (129/100)*cos (π/8)) ∧
    (3*π/8 < width (129/100) a ↔ (129/100)*cos (π/8) < a) := by
  have h : 3*π/8 ∈ Set.Ioo (0:ℝ) (π/2) := ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  rw [width_lt (by norm_num) h,lt_width (by norm_num) h,
      show 3*π/8 = π/2 - π/8 by ring, sin_pi_div_two_sub]
  exact ⟨Iff.rfl,Iff.rfl⟩

private theorem thick_sector (x y t v : ℝ)
    (ha : width (129/100) (x-1/2) < π/2-v)
    (hb : v < width (129/100) (y+1/2))
    (hc : π/2-t ≤ width (129/100) (x+1/2))
    (hd : width (129/100) (y-1/2) ≤ t) :
    v-t < sector (129/100) x y := by
  have hu : v < upperEnd (129/100) x y := lt_min (by linarith) hb
  have hl : lower (129/100) x y ≤ t := max_le (by linarith) hd
  rw [sector_value (by norm_num)]
  exact lt_of_lt_of_le (by linarith) (le_max_left _ _)

private theorem full_width {x : ℝ} (h : 129/100 ≤ x) : width (129/100) x = π/2 := by
  rw [width, arcsin_of_one_le ((one_le_div (by norm_num : (0:ℝ)<129/100)).mpr h),
    max_eq_left pi_div_two_pos.le]

private theorem empty_width {x : ℝ} (h : x ≤ 0) : width (129/100) x = 0 := by
  exact max_eq_right (arcsin_nonpos.mpr (div_nonpos_of_nonpos_of_nonneg h (by norm_num)))

private theorem right_sector_symm (x y : ℝ) :
    sector (129/100) x y = sector (129/100) y x := by
  rw [sector_cap (by norm_num),sector_cap (by norm_num)]
  unfold diff4 cap
  simp only [add_comm (width _ (x+1/2)) _,add_comm (width _ (x-1/2)) _]
  ring

private theorem sectors (x y : ℝ) :
    sector (129/100) x y + sector (129/100) x (-y) ≤ angular ⟨x,y,0⟩ (129/100) := by
  rw [quarters, right_sector_symm x (-y)]
  dsimp only
  have hg (a b : ℝ) : 0 ≤ sector (129/100) a b := by
    rw [sector_value (by norm_num)]
    exact le_max_right _ _
  linarith only [hg y (-x),hg (-x) (-y)]

theorem strict_axial (x : ℝ) (hx : 80657/100000 ≤ x) (hx' : x ≤ (√17-1)/2) :
    π/4 < angular ⟨x,0,0⟩ (129/100) := by
  have hu : x ≤ 8/5 := hx'.trans facts.2.1.le
  obtain ⟨_,hs,hc,_⟩ := trig_eighth
  have h : π/8-0 < sector (129/100) x 0 := by
    apply thick_sector
    · rw [show π/2-π/8 = 3*π/8 by ring, (width_three_eighths _).1]
      linarith
    · rw [(width_eighth _).2]
      linarith
    · rw [full_width (by linarith),sub_zero]
    · rw [empty_width (by norm_num)]
  have hg := sectors x 0
  rw [neg_zero] at hg
  linarith

theorem strict_diagonal : π/4 < angular ⟨u,u,0⟩ (129/100) := by
  obtain ⟨hs,_,_,hc⟩ := trig_eighth
  obtain ⟨hl,hu⟩ := u_approx
  have h : 3*π/8 - π/8 < sector (129/100) u u := by
    apply thick_sector
    · rw [show π/2-3*π/8 = π/8 by ring, (width_eighth _).1]
      linarith
    · rw [(width_three_eighths _).2]
      linarith
    · rw [show π/2-π/8 = 3*π/8 by ring]
      exact ((width_three_eighths _).2.mpr (by linarith)).le
    · exact ((width_eighth _).1.mpr (by linarith)).le
  have hg := sectors u u
  have hp : 0 ≤ sector (129/100) u (-u) := by
    rw [sector_value (by norm_num)]
    exact le_max_right _ _
  linarith

theorem strict_noncorner (q : Square)
    (he : Extremal (max |q.a| |q.b|) (min |q.a| |q.b|))
    (hn : ¬ (|q.a|=1 ∧ |q.b|=1)) :
    π/4 < angular q (129/100) := by
  rw [angular_canonical q (by norm_num),canonical]
  rcases he with ⟨h,ha,hb⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
  · rw [h]
    exact strict_axial _ ha hb
  · rw [h1,h2]
    exact strict_diagonal
  · exfalso
    apply hn
    exact ⟨le_antisymm ((le_max_left _ _).trans h1.le) (h2.ge.trans (min_le_left _ _)),
           le_antisymm ((le_max_right _ _).trans h1.le) (h2.ge.trans (min_le_right _ _))⟩

theorem strict_smaller (q : Square) (hw : q.far < 9/2)
    (he : Extremal (max |q.a| |q.b|) (min |q.a| |q.b|)) :
    π/4 < angular q (129/100) := by
  refine strict_noncorner q he ?_
  rintro ⟨ha,hb⟩
  rw [Square.far, ha, hb] at hw
  norm_num at hw

end
end Twelve.TenArc
