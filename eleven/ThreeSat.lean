module
public import DiskTwelveCore
@[expose] public section

namespace Twelve.Three
open Real
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-- Four overlapping open intervals have common intersection. -/
private theorem meet4 {l₁ l₂ l₃ l₄ u₁ u₂ u₃ u₄ : ℝ}
    (h₁ : l₁ < u₁ ∧ l₁ < u₂ ∧ l₁ < u₃ ∧ l₁ < u₄)
    (h₂ : l₂ < u₁ ∧ l₂ < u₂ ∧ l₂ < u₃ ∧ l₂ < u₄)
    (h₃ : l₃ < u₁ ∧ l₃ < u₂ ∧ l₃ < u₃ ∧ l₃ < u₄)
    (h₄ : l₄ < u₁ ∧ l₄ < u₂ ∧ l₄ < u₃ ∧ l₄ < u₄) :
    ∃ x, (l₁ < x ∧ x < u₁) ∧ (l₂ < x ∧ x < u₂) ∧
      (l₃ < x ∧ x < u₃) ∧ (l₄ < x ∧ x < u₄) := by
  have h : max l₁ (max l₂ (max l₃ l₄)) < min u₁ (min u₂ (min u₃ u₄)) := by
    simp only [max_lt_iff]
    simp only [lt_min_iff]
    exact ⟨h₁, h₂, h₃, h₄⟩
  obtain ⟨x,hx,hx'⟩ := exists_between h
  simp only [max_lt_iff, lt_min_iff] at hx hx'
  exact ⟨x, ⟨hx.1,hx'.1⟩, ⟨hx.2.1,hx'.2.1⟩, ⟨hx.2.2.1,hx'.2.2.1⟩, hx.2.2.2,hx'.2.2.2⟩

/-- Fourier–Motzkin elimination of one coordinate of a common interior point. -/
private theorem commonX {c s X Y : ℝ} (hc : 0 < c) (hs : 0 < s) (he : c^2 + s^2 = 1)
    (hX : |X| < (1+c+s)/2) (hY : |Y| < (1+c+s)/2)
    (hx : |c*X - s*Y| < (1+c+s)/2) (hy : |s*X + c*Y| < (1+c+s)/2) :
    ∃ x, (-1/2 < x ∧ x < 1/2) ∧
      ((X-(1+s)/2)/c < x ∧ x < (X+(1+s)/2)/c) ∧
      ((-Y-(1+c)/2)/s < x ∧ x < (-Y+(1+c)/2)/s) ∧
      (c*X - s*Y - (c+s)/2 < x ∧ x < c*X - s*Y + (c+s)/2) := by
  rw [abs_lt] at hX hY hx hy
  have ex : X - c*(c*X - s*Y) = s*(s*X + c*Y) := by linear_combination -X * he
  have ey : Y + s*(c*X - s*Y) = c*(s*X + c*Y) := by linear_combination -Y * he
  apply meet4
  · exact ⟨by norm_num, (lt_div_iff₀ hc).2 (by linarith only [hX]),
      (lt_div_iff₀ hs).2 (by linarith only [hY]), by linarith only [hx]⟩
  · refine ⟨(div_lt_iff₀ hc).2 (by linarith only [hX]),
      (div_lt_div_iff_of_pos_right hc).2 (by linarith only [hs]),
      (div_lt_div_iff₀ hc hs).2 ?_, (div_lt_iff₀ hc).2 ?_⟩
    · linarith only [hy, he]
    · linarith only [ex, mul_lt_mul_of_pos_left hy.2 hs, he, sq_nonneg c]
  · refine ⟨(div_lt_iff₀ hs).2 (by linarith only [hY]),
      (div_lt_div_iff₀ hs hc).2 ?_,
      (div_lt_div_iff_of_pos_right hs).2 (by linarith only [hc]), (div_lt_iff₀ hs).2 ?_⟩
    · linarith only [hy, he]
    · linarith only [ey, mul_lt_mul_of_pos_left hy.1 hc, he, sq_nonneg s]
  · refine ⟨by linarith only [hx], (lt_div_iff₀ hc).2 ?_, (lt_div_iff₀ hs).2 ?_,
      by linarith only [hc,hs]⟩
    · linarith only [ex, mul_lt_mul_of_pos_left hy.1 hs, he, sq_nonneg c]
    · linarith only [ey, mul_lt_mul_of_pos_left hy.2 hc, he, sq_nonneg s]

private theorem commonY {c s X Y x : ℝ} (hc : 0 < c) (hs : 0 < s) (he : c^2 + s^2 = 1)
    (hx : (X-(1+s)/2)/c < x ∧ x < (X+(1+s)/2)/c)
    (hy : (-Y-(1+c)/2)/s < x ∧ x < (-Y+(1+c)/2)/s)
    (hd : c*X - s*Y - (c+s)/2 < x ∧ x < c*X - s*Y + (c+s)/2) :
    ∃ y, |y| < 1/2 ∧ |c*x + s*y - X| < 1/2 ∧ |c*y - s*x - Y| < 1/2 := by
  rw [div_lt_iff₀ hc, lt_div_iff₀ hc] at hx
  rw [div_lt_iff₀ hs, lt_div_iff₀ hs] at hy
  have h₁ : (-1:ℝ)/2 < 1/2 ∧ -1/2 < (X-c*x+1/2)/s ∧ -1/2 < (Y+s*x+1/2)/c ∧ (-1:ℝ)/2 < 1/2 :=
    ⟨by norm_num, (lt_div_iff₀ hs).2 (by linarith only [hx]), (lt_div_iff₀ hc).2
      (by linarith only [hy]), by norm_num⟩
  have h₂ : (X-c*x-1/2)/s < 1/2 ∧ (X-c*x-1/2)/s < (X-c*x+1/2)/s ∧
      (X-c*x-1/2)/s < (Y+s*x+1/2)/c ∧ (X-c*x-1/2)/s < 1/2 := by
    refine ⟨(div_lt_iff₀ hs).2 (by linarith only [hx]), (div_lt_div_iff_of_pos_right hs).2
      (by linarith), (div_lt_div_iff₀ hs hc).2 ?_, (div_lt_iff₀ hs).2 (by linarith only [hx])⟩
    linarith only [hd, congrArg (x * ·) he]
  have h₃ : (Y+s*x-1/2)/c < 1/2 ∧ (Y+s*x-1/2)/c < (X-c*x+1/2)/s ∧
      (Y+s*x-1/2)/c < (Y+s*x+1/2)/c ∧ (Y+s*x-1/2)/c < 1/2 := by
    refine ⟨(div_lt_iff₀ hc).2 (by linarith only [hy]), (div_lt_div_iff₀ hc hs).2 ?_,
      (div_lt_div_iff_of_pos_right hc).2 (by linarith), (div_lt_iff₀ hc).2 (by linarith only [hy])⟩
    linarith only [hd, congrArg (x * ·) he]
  obtain ⟨y,h₁,h₂,h₃,_⟩ := meet4 (l₄ := (-1:ℝ)/2) h₁ h₂ h₃ h₁
  rw [div_lt_iff₀ hs,lt_div_iff₀ hs] at h₂
  rw [div_lt_iff₀ hc,lt_div_iff₀ hc] at h₃
  exact ⟨y,abs_lt.mpr ⟨by linarith only [h₁],h₁.2⟩,abs_lt.mpr (by constructor <;> linarith only [h₂]),
    abs_lt.mpr (by constructor <;> linarith only [h₃])⟩

private theorem commonPos {c s X Y : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (he : c^2 + s^2 = 1)
    (hX : |X| < (1+c+s)/2) (hY : |Y| < (1+c+s)/2)
    (hx : |c*X - s*Y| < (1+c+s)/2) (hy : |s*X + c*Y| < (1+c+s)/2) :
    ∃ x y, |x| < 1/2 ∧ |y| < 1/2 ∧ |c*x + s*y - X| < 1/2 ∧ |c*y - s*x - Y| < 1/2 := by
  rcases hc.eq_or_lt with hc|hc
  · subst c
    have : s = 1 := by nlinarith
    subst s
    refine ⟨-Y/2,X/2,?_⟩
    rw [abs_lt] at hX hY
    simp only [abs_lt]
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
      by linarith,by linarith⟩
  rcases hs.eq_or_lt with hs|hs
  · subst s
    have : c = 1 := by nlinarith
    subst c
    refine ⟨X/2,Y/2,?_⟩
    rw [abs_lt] at hX hY
    simp only [abs_lt]
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
      by linarith,by linarith⟩
  obtain ⟨x,h₁,h₂,h₃,h₄⟩ := commonX hc hs he hX hY hx hy
  obtain ⟨y,hy⟩ := commonY hc hs he h₂ h₃ h₄
  exact ⟨x,y,abs_lt.mpr ⟨by linarith only [h₁],h₁.2⟩,hy⟩

private theorem common {c s X Y : ℝ} (he : c^2 + s^2 = 1)
    (hX : |X| < (1+|c|+|s|)/2) (hY : |Y| < (1+|c|+|s|)/2)
    (hx : |c*X - s*Y| < (1+|c|+|s|)/2) (hy : |s*X + c*Y| < (1+|c|+|s|)/2) :
    ∃ x y, |x| < 1/2 ∧ |y| < 1/2 ∧ |c*x + s*y - X| < 1/2 ∧ |c*y - s*x - Y| < 1/2 := by
  have sg (z : ℝ) : ∃ e : ℝ, |e| = 1 ∧ e^2 = 1 ∧ |z| = e*z := by
    rcases le_total 0 z with h|h
    · exact ⟨1,abs_one,one_pow _,by rw [abs_of_nonneg h,one_mul]⟩
    · exact ⟨-1,by norm_num,by norm_num,by rw [abs_of_nonpos h,neg_one_mul]⟩
  obtain ⟨a,ha,ha',ha''⟩ := sg c
  obtain ⟨b,hb,hb',hb''⟩ := sg s
  have he' : |c|^2 + |s|^2 = 1 := by simpa only [sq_abs] using he
  have hY' : |a*b*Y| < (1+|c|+|s|)/2 := by simpa only [abs_mul,ha,hb,one_mul] using hY
  have hx' : abs (|c| *X - |s| *(a*b*Y)) < (1+|c|+|s|)/2 := by
    rw [show |c| *X - |s| *(a*b*Y) = a*(c*X-s*Y) by
      rw [ha'',hb''];linear_combination -a*s*Y*hb', abs_mul, ha, one_mul]
    exact hx
  have hy' : abs (|s| *X + |c| *(a*b*Y)) < (1+|c|+|s|)/2 := by
    rw [show |s| *X + |c| *(a*b*Y) = b*(s*X+c*Y) by
      rw [ha'',hb''];linear_combination b*c*Y*ha', abs_mul, hb, one_mul]
    exact hy
  obtain ⟨x,y,h₁,h₂,h₃,h₄⟩ := commonPos (abs_nonneg c) (abs_nonneg s) he' hX hY' hx' hy'
  refine ⟨a*x,b*y,by simpa only [abs_mul,ha,one_mul],by simpa only [abs_mul,hb,one_mul],?_,?_⟩
  · rw [show c*(a*x)+s*(b*y)-X = |c| *x+|s| *y-X by rw [ha'',hb''];ring]
    exact h₃
  · rw [show |c| *y-|s| *x-a*b*Y = a*b*(c*(b*y)-s*(a*x)-Y) by
      rw [ha'',hb''];linear_combination -a*c*y*hb' + b*s*x*ha',abs_mul,abs_mul,ha,hb,
      one_mul,one_mul] at h₄
    exact h₄

/-- The eight signed separating-axis tests, in the two local frames. -/
theorem sat {q r : Square} (hd : ∀ p, q.inside p → ¬r.inside p) :
    let c := cos (r.θ-q.θ)
    let s := sin (r.θ-q.θ)
    let H := (1+|c|+|s|)/2
    H ≤ |c*r.a-s*r.b-q.a| ∨ H ≤ |s*r.a+c*r.b-q.b| ∨
    H ≤ |r.a-c*q.a-s*q.b| ∨ H ≤ |r.b+s*q.a-c*q.b| := by
  intro c s H
  have he : c^2 + s^2 = 1 := (add_comm _ _).trans (sin_sq_add_cos_sq _)
  by_contra! h
  let X := r.a-c*q.a-s*q.b
  let Y := r.b+s*q.a-c*q.b
  have hX : |X| < H := h.2.2.1
  have hY : |Y| < H := h.2.2.2
  have hx : |c*X-s*Y| < H := by
    rw [show c*X-s*Y = c*r.a-s*r.b-q.a by unfold X Y; linear_combination -q.a*he]
    exact h.1
  have hy : |s*X+c*Y| < H := by
    rw [show s*X+c*Y = s*r.a+c*r.b-q.b by unfold X Y; linear_combination -q.b*he]
    exact h.2.1
  obtain ⟨x,y,hx',hy',hX',hY'⟩ := common he hX hY hx hy
  let p : Point := (x+q.a,y+q.b)
  apply hd (frame (-q.θ) p)
  · unfold Square.inside
    rw [frame_inv]
    simpa only [p,add_sub_cancel_right] using And.intro hx' hy'
  · have hu : (frame r.θ (frame (-q.θ) p)).1-r.a = c*x+s*y-X := by
      simp only [p,X,c,s,frame,sin_neg,cos_neg,sin_sub,cos_sub]
      ring
    have hv : (frame r.θ (frame (-q.θ) p)).2-r.b = c*y-s*x-Y := by
      simp only [p,Y,c,s,frame,sin_neg,cos_neg,sin_sub,cos_sub]
      ring
    unfold Square.inside
    rw [hu,hv]
    exact ⟨hX',hY'⟩

/-- Very close first-quadrant frames force interior overlap. -/
theorem spacing {q r : Square}
    (hq : 0 ≤ q.a ∧ q.a ≤ 80657/100000 ∧ 0 ≤ q.b ∧ q.b ≤ 80657/100000)
    (hr : 0 ≤ r.a ∧ r.a ≤ 80657/100000 ∧ 0 ≤ r.b ∧ r.b ≤ 80657/100000)
    (hd : ∀ p, q.inside p → ¬ r.inside p)
    (h : q.θ ≤ r.θ) : q.θ + π/9 < r.θ := by
  by_contra! hh
  let t := r.θ-q.θ
  have ht : 0 ≤ t := by unfold t;linarith
  have ht' : t ≤ π/9 := by unfold t;linarith
  have hs : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht (by linarith [pi_pos])
  have hs' : sin t ≤ 35/100 := (sin_le ht).trans (by linarith [pi_lt_d2])
  have hc : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  have hc' : 93/100 ≤ cos t := by nlinarith only [hc,hs,hs',sin_sq_add_cos_sq t]
  have ub (x : ℝ) (h₁ : 0 ≤ x) (h₂ : x ≤ 80657/100000) :
      (0 ≤ cos t*x ∧ cos t*x ≤ 80657/100000) ∧
      (0 ≤ sin t*x ∧ sin t*x ≤ sin t * (80657/100000)) :=
    ⟨⟨mul_nonneg hc h₁, (mul_le_of_le_one_left h₁ (cos_le_one t)).trans h₂⟩,
      mul_nonneg hs h₁, mul_le_mul_of_nonneg_left h₂ hs⟩
  have qa := ub q.a hq.1 hq.2.1
  have qb := ub q.b hq.2.2.1 hq.2.2.2
  have ra := ub r.a hr.1 hr.2.1
  have rb := ub r.b hr.2.2.1 hr.2.2.2
  have e := sat hd
  dsimp only at e
  rw [show r.θ-q.θ = t by rfl] at e
  simp only [abs_of_nonneg hc,abs_of_nonneg hs,le_abs] at e
  rcases e with (e|e)|(e|e)|(e|e)|(e|e) <;>
    linarith only [e,hc',hs,hs',hq,hr,qa,qb,ra,rb]
