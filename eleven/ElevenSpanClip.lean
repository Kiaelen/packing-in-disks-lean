module

public import ElevenSpanTrig

@[expose] public section

/-! ## An overlap test using a clipped point and the inscribed disk -/
namespace ElevenOuter.Span
open Twelve Twelve.Rigid Real
noncomputable section

/-- A point in the open unit interval, with a bound on its distance
from the prescribed coordinate. -/
private theorem clipped (z : ℝ) :
    ∃ c : ℝ, |c| < 1/2 ∧ |c-z| ≤ max 0 (|z|-499/1000) := by
  rcases lt_or_ge z (-499/1000) with h | h
  · refine ⟨-499/1000,by norm_num,le_trans ?_ (le_max_right _ _)⟩
    rw [abs_of_nonneg (by linarith : 0 ≤ -499/1000-z),abs_of_neg (by linarith : z < 0)]
    linarith
  rcases lt_or_ge (499/1000) z with h' | h'
  · refine ⟨499/1000,by norm_num,le_trans ?_ (le_max_right _ _)⟩
    rw [abs_of_nonpos (by linarith : 499/1000-z ≤ 0),abs_of_pos (by linarith : 0 < z)]
    linarith
  exact ⟨z,abs_lt.mpr ⟨by linarith,by linarith⟩,by rw [sub_self,abs_zero]; exact le_max_left _ _⟩

private theorem clip_norm (x y : ℝ) (hx : x ≤ 99/100) (hy : y ≤ 99/100)
    (h : x^2+y^2 ≤ 13/10) :
    (max 0 (x-499/1000))^2+(max 0 (y-499/1000))^2 < 1/4 := by
  have hu (t : ℝ) (ht : t ≤ 99/100) : (max 0 (t-499/1000))^2 < 1/4 := by
    have hv : max 0 (t-499/1000) ≤ 491/1000 := max_le (by norm_num) (by linarith)
    linarith only [pow_le_pow_left₀ (le_max_left _ _) hv 2]
  rcases le_total x (499/1000) with ha | ha
  · rw [max_eq_left (sub_nonpos.mpr ha),zero_pow (by decide : 2 ≠ 0),zero_add]
    exact hu y hy
  rcases le_total y (499/1000) with hb | hb
  · rw [max_eq_left (sub_nonpos.mpr hb),zero_pow (by decide : 2 ≠ 0),add_zero]
    exact hu x hx
  rw [max_eq_right (sub_nonneg.mpr ha),max_eq_right (sub_nonneg.mpr hb)]
  by_contra! he
  have hs : x+y ≤ 1552/1000 := by linarith only [he,h]
  rcases le_total (x+y) (149/100) with hp | hp
  · have hsum : (x-499/1000)+(y-499/1000) ≤ 492/1000 := by linarith
    linarith only [he,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb),
      pow_le_pow_left₀ (by linarith only [ha,hb]) hsum 2]
  · linarith only [he,hs,hp,mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy),
      mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hs)]

theorem no_clip {q o : Square} (sep : ∀ z, q.inside z → ¬o.inside z)
    {x y : ℝ} (hx : (frame q.θ (center o)).1-q.a = x)
    (hy : (frame q.θ (center o)).2-q.b = y) (hx' : |x| ≤ 99/100) (hy' : |y| ≤ 99/100)
    (hn : x^2+y^2 ≤ 13/10) : False := by
  obtain ⟨a,ha,ha'⟩ := clipped x
  obtain ⟨b,hb,hb'⟩ := clipped y
  let z := frame (-q.θ) (q.a+a,q.b+b)
  have hi : q.inside z := by
    simp only [Square.inside,z,frame_inv,add_sub_cancel_left]
    exact ⟨ha,hb⟩
  apply sep _ hi
  apply inscribed_ball
  rw [← norm_frame q.θ,frame_sub]
  simp only [z,frame_inv,norm2,Prod.fst_sub,Prod.snd_sub]
  rw [show q.a+a-(frame q.θ (center o)).1 = a-x by linarith only [hx],
    show q.b+b-(frame q.θ (center o)).2 = b-y by linarith only [hy]]
  have hm := clip_norm |x| |y| hx' hy' (by rwa [sq_abs,sq_abs])
  linarith only [hm,pow_le_pow_left₀ (abs_nonneg _) ha' 2,pow_le_pow_left₀ (abs_nonneg _) hb' 2,
    sq_abs (a-x),sq_abs (b-y)]

private theorem projection_sum {d D δ : ℝ} (hd : 1 ≤ d) (hd' : d ≤ 115/100)
    (hD : 1 ≤ D) (hD' : D ≤ 157/100) (he : |δ| ≤ gapLimit) :
    |D*cos δ-d| + |D*sin δ| ≤ 1222/1000 := by
  obtain ⟨hc,hs⟩ := gap_cos he
  have hp : 0 ≤ D := by linarith
  rw [abs_mul,abs_of_nonneg hp]
  rcases le_total d (D*cos δ) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have hu : cos δ + |sin δ| ≤ 1415/1000 := by
      nlinarith only [sin_sq_add_cos_sq δ,sq_abs (sin δ),sq_nonneg (cos δ-|sin δ|)]
    linarith only [hd,hD',mul_le_mul_of_nonneg_left hu hp]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [hd',hD',mul_le_mul_of_nonneg_left hs hp,mul_le_mul_of_nonneg_left hc hp]

private theorem rotated (A B c s : ℝ) (ha : |A|+|B| ≤ 1222/1000)
    (hc : |c| ≤ 81/100) (hs : |s| ≤ 81/100) : |A*c+B*s| ≤ 99/100 := by
  have h := abs_add_le (A*c) (B*s)
  rw [abs_mul,abs_mul] at h
  linarith only [h,ha,mul_le_mul_of_nonneg_left hc (abs_nonneg A),
    mul_le_mul_of_nonneg_left hs (abs_nonneg B)]

theorem relative (d D δ a : ℝ) (hd : 1 ≤ d) (hd' : d ≤ 115/100)
    (hD : 1 ≤ D) (hD' : D ≤ 157/100) (he : |δ| ≤ gapLimit)
    (hc : |cos a| ≤ 81/100) (hs : |sin a| ≤ 81/100) :
    |D*cos (a+δ) - d*cos a| ≤ 99/100 ∧
    |D*sin (a+δ) - d*sin a| ≤ 99/100 ∧
    (D*cos (a+δ) - d*cos a)^2 + (D*sin (a+δ) - d*sin a)^2 ≤ 13/10 := by
  have ht := projection_sum hd hd' hD hD' he
  have h₁ := rotated _ _ _ (-sin a) ht hc (by rwa [abs_neg])
  have h₂ := rotated _ _ _ _ ht hs hc
  rw [cos_add,sin_add]
  constructor
  · rwa [show D*(cos a*cos δ - sin a*sin δ)-d*cos a =
      (D*cos δ-d)*cos a + (D*sin δ)*(-sin a) by ring]
  constructor
  · rwa [show D*(sin a*cos δ + cos a*sin δ)-d*sin a =
      (D*cos δ-d)*sin a + (D*sin δ)*cos a by ring]
  have hnorm : D^2+d^2-2*d*D*cos δ ≤ 13/10 := by
    have hco := mul_le_mul_of_nonneg_left (gap_cos he).1
      (show 0 ≤ d*D by exact mul_nonneg (by linarith) (by linarith))
    have hm := mul_nonneg (show 0 ≤ 257/100-2*(694/1000)*d by linarith) (sub_nonneg.mpr hD')
    linarith only [hd,hco,hm,mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hd'),
      mul_nonneg (sub_nonneg.mpr hD) (sub_nonneg.mpr hD')]
  refine le_of_eq_of_le ?_ hnorm
  linear_combination ((D*cos δ-d)^2+(D*sin δ)^2)*sin_sq_add_cos_sq a +
    D^2*sin_sq_add_cos_sq δ

end
end ElevenOuter.Span
