module
public import EndpointDualData

@[expose] public section

/-! ## The oriented support envelope of an outer square at its arc endpoint -/
namespace ElevenPilot
open Twelve Real ElevenOuter ElevenPilot.Sep
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192
namespace EndpointDual

def sampleOf (o : Square) (l : ℝ) : Sample :=
  ⟨10000*o.a,10000*o.b,10000*(r*cos (hi o.a o.b)),10000*(r*sin (hi o.a o.b)),
   10000*l,100000000*((1107/500)*√(1+l^2)-1-l)⟩

private theorem valid {o : Square} (ho : Normalized o) (oo : ¬Inner o)
    {l : ℝ} (hl : 0 ≤ l) (hu : l ≤ 3/2) : Valid (sampleOf o l) := by
  have hn : 1 ≤ o.a^2+o.b^2 := le_of_not_gt oo
  have hx : 707/1000 ≤ o.a := by
    by_contra! bad
    nlinarith only [bad,ho.large,hn,pow_le_pow_left₀ (abs_nonneg o.b) ho.folded 2,sq_abs o.b]
  have hx' : o.a ≤ 1657/1000 := by
    nlinarith only [ho.wall,abs_nonneg o.b,sq_nonneg (|o.b|)]
  have hy : |o.b| ≤ 107/100 := by
    have h := pow_le_pow_left₀ (show 0≤|o.b|+1/2 by positivity)
      (add_le_add_left ho.folded (1/2)) 2
    nlinarith only [h,ho.wall]
  have ht := arc ho.folded hn ho.wall
  have he := arc_closed ho.folded hn ho.wall (hi o.a o.b) (ht.2.1.trans ht.2.2.1).le le_rfl
  have hs := sq_sqrt (show 0≤1+l^2 by positivity)
  constructor <;> simp only [sampleOf]
  · linarith only [hx]
  · linarith only [hx']
  · linarith only [abs_le.mp hy]
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<10000)]
    linarith only [ho.folded]
  · linarith only [hn]
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<10000)]
    linarith only [ho.wall]
  · linarith only [hx,abs_le.mp he.1]
  · unfold r
    linarith only [sin_sq_add_cos_sq (hi o.a o.b)]
  · rw [abs_le]
    constructor <;> linarith only [abs_le.mp he.2]
  · linarith only [hl]
  · linarith only [hu]
  · have h : 1+l ≤ 1107/500*√(1+l^2) := by
      by_contra! bad
      nlinarith only [bad,hs,sqrt_nonneg (1+l^2),sq_nonneg (l-1),sq_nonneg l]
    linarith only [h]
  · linarith only [hs]

private theorem contacts {o : Square} {l : ℝ} (ho : Normalized o) (oo : ¬Inner o)
    (v : Valid (sampleOf o l)) :
    Contact (sampleOf o l) 0 ∨ Contact (sampleOf o l) 1 ∨ Contact (sampleOf o l) 2 := by
  have ax := v.lo
  have au := v.hi
  have bl := v.bl
  simp only [sampleOf] at ax au bl
  have hx : 0 < r*cos (hi o.a o.b) := by
    have hn : 1 ≤ o.a^2+o.b^2 := le_of_not_gt oo
    have ht := arc ho.folded hn ho.wall
    have he := arc_closed ho.folded hn ho.wall (hi o.a o.b) (ht.2.1.trans ht.2.2.1).le le_rfl
    linarith only [ax,abs_le.mp he.1]
  have hπ : hi o.a o.b ≠ π/2 := by
    intro h
    rw [h,cos_pi_div_two,mul_zero] at hx
    exact lt_irrefl _ hx
  have hm : hi o.a o.b = arccos ((o.a-1/2)/r) ∨
      hi o.a o.b = min (arcsin ((o.b+1/2)/r))
        (if o.b<0 ∧ o.a+1/2<r then -arccos ((o.a+1/2)/r) else π/2) :=
    min_choice _ _
  rcases hm with h|h
  · right; left
    simp only [Contact,sampleOf,h,↓reduceIte]
    have hlo : -1 ≤ (o.a-1/2)/r := by unfold r; linarith only [ax]
    have hhi : (o.a-1/2)/r ≤ 1 := by unfold r; linarith only [au]
    have ht : arccos ((o.a-1/2)/r) ≤ π/2 := h ▸ hi_le o.a o.b
    have hp := sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg _)
      (ht.trans (by linarith only [pi_pos]))
    rw [cos_arccos hlo hhi]
    unfold r at *
    constructor <;> linarith only [hp]
  · rcases min_choice (arcsin ((o.b+1/2)/r))
        (if o.b<0 ∧ o.a+1/2<r then -arccos ((o.a+1/2)/r) else π/2) with h'|h'
    · left
      have he := h.trans h'
      have hlo : -1 ≤ (o.b+1/2)/r := by unfold r; linarith only [bl]
      have hhi : (o.b+1/2)/r ≤ 1 := by
        by_contra! hn
        exact hπ (he.trans (arcsin_of_one_le hn.le))
      change 10000*(r*sin (hi o.a o.b)) = 10000*o.b+5000
      rw [he,sin_arcsin hlo hhi]
      unfold r
      ring
    · right; right
      have he := h.trans h'
      split at he
      · next hb =>
        have hlo : -1 ≤ (o.a+1/2)/r := by unfold r; linarith only [ax]
        have hhi : (o.a+1/2)/r ≤ 1 := (div_le_one r_pos).mpr hb.2.le
        change 10000*(r*cos (hi o.a o.b)) = 10000*o.a+5000 ∧ 10000*o.b≤0
        rw [he,cos_neg,cos_arccos hlo hhi]
        constructor
        · unfold r; ring
        · linarith only [hb]
      · exact (hπ he).elim

private theorem clip_bound (x t : ℝ) : x*t-50000000*|t| ≤ clip x*|t| := by
  rw [clip]
  have h := mul_le_mul_of_nonneg_right (le_max_right 0 (|x|-50000000)) (abs_nonneg t)
  linarith only [h,show x*t ≤ |x| * |t| by rw [←abs_mul]; exact le_abs_self _]

theorem support (v : Sample) (hv : Valid v) (h : Goal v)
    {c s : ℝ} (he : c^2+s^2=1) :
    vx v*c+vy v*s-50000000*(|c|+|s|) ≤ v.d := by
  have hw : (clip (vx v)^2+clip (vy v)^2)*(|c|^2+|s|^2)≤v.d^2 := by
    rw [sq_abs,sq_abs,he,mul_one]
    exact h
  linarith only [cauchy2 hv.dl hw,clip_bound (vx v) c,clip_bound (vy v) s]

end EndpointDual

open EndpointDual in
theorem endpoint_dual {o : Square} (ho : Normalized o) (oo : ¬Inner o)
    (n l : ℝ) (hl : 0 ≤ l) (hu : l ≤ 3/2) :
    o.a*cos (n-o.θ)+o.b*sin (n-o.θ)-tax (n-o.θ)/2 +
      l*r*sin (n-endpoint o) ≤ (1107/500)*√(1+l^2)-1-l := by
  have v := valid ho oo hl hu
  have h := distance v (contacts ho oo v)
  have z := support _ v h (cos_sq_add_sin_sq (n-o.θ))
  simp only [vx,vy,sampleOf] at z
  rw [tax,endpoint,← sub_sub,sin_sub (n-o.θ)]
  linarith only [z]

end
end ElevenPilot
