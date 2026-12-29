module

public import TenArcCompare
public import TenArcSector

@[expose] public section

/-!
# Eight non-narrow unit squares occupy the entire test circle

A non-narrow square inside the closed disk of squared radius 9/2 cuts
at least π/4 radians out of the test circle. The possible equality
coordinates are an axial interval and two diagonal pairs.
-/
namespace Twelve.TenArc
open Real Ten
noncomputable section

/-- The axial family (A), the diagonal tangent pair (D), and a corner (C). -/
def Extremal (x y : ℝ) : Prop :=
  (y=0 ∧ 80657/100000 ≤ x ∧ x ≤ (√17-1)/2) ∨
  (x=u ∧ y=u) ∨ (x=1 ∧ y=1)

structure Domain (x y : ℝ) : Prop where
  hy : 0 ≤ y
  hxy : y ≤ x
  hw : (x+1/2)^2+(y+1/2)^2 ≤ 9/2
  hn : 1 ≤ x^2+y^2 ∨ 80657/100000 ≤ x

variable {x y : ℝ}

theorem Domain.hx (d : Domain x y) : u ≤ x := by
  have hy := d.hy
  have hxy := d.hxy
  rcases d.hn with h | h
  · nlinarith [u_bounds.1]
  · linarith [u_approx.2]

theorem Domain.hL (d : Domain x y) : x ≤ (√17-1)/2 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17)
  have h1 := Real.sqrt_nonneg (17:ℝ)
  have hd := d.hw
  have hy := d.hy
  nlinarith [sq_nonneg y]

theorem Domain.hup (d : Domain x y) : x ≤ 8/5 :=
  d.hL.trans facts.2.1.le

theorem Domain.hy1 (d : Domain x y) : y ≤ 1 := by
  have hxy := d.hxy
  have hw := d.hw
  nlinarith

theorem Domain.outer (d : Domain x y) (hh : x+1/2 < r) :
    1/2 ≤ y ∧ 1 ≤ x^2+y^2 := by
  have hx := d.hx
  have hx' : x < 80657/100000 := by linarith [r_approx.2]
  have hd := d.hn.resolve_right (not_le.mpr hx')
  have hy := d.hy
  have hsq := pow_le_pow_left₀ (u_pos.le.trans hx) hx'.le 2
  exact ⟨by nlinarith,hd⟩

/-- Lower endpoint on the lower horizontal side. -/
theorem horizontal (d : Domain x y) :
    π/4 ≤ hi x y - S (y-1/2) ∧ (hi x y - S (y-1/2) = π/4 → Extremal x y) := by
  have hx := d.hx
  have ha := d.hup
  have hy := d.hy1
  have hb := d.hy
  have h1 : 0 ≤ x-1/2 := by linarith [u_bounds.2.1]
  have h2 : x-1/2 ≤ r := by linarith [r_approx.1]
  have h3 : y-1/2 ≤ r := by linarith [r_approx.1]
  unfold hi
  rcases le_total (π/2 - S (x-1/2)) (S (y+1/2)) with h|h
  · rw [min_eq_left h]
    obtain ⟨hh,he⟩ := near (x-1/2) (y-1/2) h1 h2 h3 (by linarith [d.hw])
    refine ⟨by linarith,fun eq => ?_⟩
    have hp := he (by linarith)
    exact Or.inr (Or.inr ⟨by linarith [hp.1],by linarith [hp.2]⟩)
  · rw [min_eq_right h]
    rcases le_total (y+1/2) r with hr | hr
    · have h4 : -r ≤ y-1/2 := by linarith [r_approx.1]
      obtain ⟨hh,he⟩ := opposite (y+1/2) (y-1/2) (by ring) hr h4
      refine ⟨hh,fun eq => Or.inl ⟨?_,?_,d.hL⟩⟩
      · linarith [(he eq).1]
      · have hy0 : y=0 := by linarith [(he eq).1]
        rcases d.hn with ho|ho
        · nlinarith [u_pos]
        · exact ho
    · rw [S_saturated hr]
      have hs := S_mono (show y-1/2 ≤ 1/2 by linarith)
      constructor
      · linarith [S_one_half_lt]
      · intro he
        exfalso
        linarith [S_one_half_lt]

/-- Lower endpoint on the right vertical side. -/
theorem vertical (d : Domain x y) (hh : x+1/2 < r) :
    π/4 ≤ hi x y - (π/2-S (x+1/2)) ∧
    (hi x y - (π/2-S (x+1/2)) = π/4 → Extremal x y) := by
  have hx := d.hx
  have ha := d.hxy
  unfold hi
  rcases le_total (π/2 - S (x-1/2)) (S (y+1/2)) with h|h
  · rw [min_eq_left h]
    obtain ⟨hg,he⟩ := opposite (x+1/2) (x-1/2) (by ring) hh.le
      (by linarith [r_pos,u_bounds.2.1])
    refine ⟨by linarith,fun eq => ?_⟩
    have hp := he (by linarith)
    exfalso
    linarith [hp.1,u_pos]
  · rw [min_eq_right h]
    obtain ⟨hb,hd⟩ := d.outer hh
    obtain ⟨hg,he⟩ := far x y hx hb hh.le (by linarith) hd
    exact ⟨by linarith,fun eq => Or.inr (Or.inl (he (by linarith)))⟩

theorem interval (d : Domain x y) :
    π/4 ≤ hi x y - lo x y ∧ (hi x y - lo x y = π/4 → Extremal x y) := by
  unfold lo
  split
  · exact horizontal d
  · next h =>
    rcases le_total (π/2-S (x+1/2)) (S (y-1/2)) with ha | ha
    · rw [max_eq_right ha]
      exact horizontal d
    · rw [max_eq_left ha]
      exact vertical d (lt_of_not_ge h)

theorem canonical_domain (q : Square) (hw : q.far ≤ 9/2)
    (hn : 1 ≤ q.a^2+q.b^2 ∨ 80657/100000 ≤ max |q.a| |q.b|) :
    Domain (max |q.a| |q.b|) (min |q.a| |q.b|) := by
  refine ⟨le_min (abs_nonneg _) (abs_nonneg _), (min_le_left _ _).trans (le_max_left _ _), ?_, ?_⟩
  · unfold Square.far at hw
    rcases le_total |q.a| |q.b| with h|h
    · rwa [max_eq_right h,min_eq_left h, add_comm]
    · rwa [max_eq_left h,min_eq_right h]
  · rcases hn with hn|hn
    · left
      rcases le_total |q.a| |q.b| with h|h
      · rwa [max_eq_right h,min_eq_left h,sq_abs,sq_abs,add_comm]
      · rwa [max_eq_left h,min_eq_right h,sq_abs,sq_abs]
    · exact Or.inr hn

/-- A non-narrow square, at any orientation, covers at least a full eighth
of the test circle, with the indicated restrictions in case of equality. -/
theorem arc (q : Square) (hw : q.far ≤ 9/2)
    (hn : 1 ≤ q.a^2+q.b^2 ∨ 80657/100000 ≤ max |q.a| |q.b|) :
    π/4 ≤ angular q r ∧ (angular q r = π/4 →
      Extremal (max |q.a| |q.b|) (min |q.a| |q.b|)) := by
  have d := canonical_domain q hw hn
  obtain ⟨hl,he⟩ := interval d
  have hg := angular_bound _ _ (le_trans (by linarith [u_bounds.2.1]) d.hx) d.hy d.hup
    (fun h => (d.outer h).1)
  rw [angular_canonical q r_pos, canonical]
  exact ⟨hl.trans hg,fun eq => he (le_antisymm (hg.trans eq.le) hl)⟩

end
end Twelve.TenArc
