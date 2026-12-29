module
public import WideMotion

@[expose] public section
/-! ## Parallel contacts via a common transverse line -/
namespace LocalEleven
open ElevenRoot SquareGrid
noncomputable section
set_option maxHeartbeats 2300000

variable {p q : Tile} {d e : Motion} {x y r u v l m : ℝ}

def rise (d : Motion) (l : ℝ) : ℝ := (1-d.s*l)/d.c
def across (d : Motion) (p : Tile) (u v : ℝ) (w : ℤ) : ℝ :=
  along u v p w-2*(u*d.dy-v*d.dx)

theorem Wide.across_ok (hd : Wide d) (p : Tile) (u v : ℝ) (w : ℤ)
    (lim : |along u v p w|+(|u|+|v|)/16 ≤ 0.9676) :
    |across d p u v w| ≤ 0.9676 := by
  have hv := proj1 (u:=u) (v:=-v) le_rfl hd.y hd.x
  rw [abs_neg,neg_mul,← sub_eq_add_neg] at hv
  unfold across
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  norm_num
  linarith only [lim,hv]

theorem Wide.rise_bounds (hd : Wide d) (hl : |l| ≤ 0.9676) :
    0.96 ≤ rise d l ∧ rise d l ≤ 1.04 ∧ 1-d.s*l+0.484*d.s^2 ≤ rise d l := by
  have hc : 0 < d.c := by linarith [hd.co]
  have h0 := mul_le_mul hd.spin hl (abs_nonneg _) (by norm_num)
  rw [← abs_mul,abs_le] at h0
  have h1 : 0.968 ≤ 1-d.s*l := by linarith only [h0]
  have h2 := mul_le_mul_of_nonneg_right h1 hd.remainder.1
  have h3 := mul_le_mul_of_nonneg_right hd.co.2 (sq_nonneg d.s)
  unfold rise
  rw [le_div_iff₀ hc,div_le_iff₀ hc,le_div_iff₀ hc]
  exact ⟨by linarith only [h0,hd.co],by linarith only [h0,hd.co],
    by linarith only [h2,h3,hd.remainder.2.2]⟩

theorem Wide.in_slice (hd : Wide d) (k f : Bool) (z : Point) (hl : |l| ≤ 0.9676)
    (hx : p.normalX k f*(2*(z.1-(d.act p).x)) +
      p.normalY k f*(2*(z.2-(d.act p).y))=x)
    (hy : p.normalX k f*(2*(z.2-(d.act p).y)) -
      p.normalY k f*(2*(z.1-(d.act p).x))=l)
    (hn : |d.c*x+d.s*l|<1) : inside (d.act p).pose 1 z := by
  let u := p.normalX k f
  let v := p.normalY k f
  have h0 : |d.c*l-d.s*x| < 1 := by
    have h1 := mul_le_mul hd.spin hn.le (abs_nonneg _) (by norm_num)
    rw [← abs_mul,abs_le] at h1
    have h2 : d.c*(d.c*l-d.s*x)=l-d.s*(d.c*x+d.s*l) := by
      linear_combination l*hd.valid.1
    have hc : 0 < d.c := by linarith [hd.co]
    rw [abs_lt]
    constructor <;> apply lt_of_mul_lt_mul_left _ hc.le <;>
      linarith only [h1,h2,hd.co,abs_le.mp hl]
  apply from_projections (d.act p) k f z
  · rw [(d.axis p k f).1,(d.axis p k f).2]
    rw [← hx,← hy] at hn
    unfold Motion.RX Motion.RY
    convert hn using 2
    ring
  · rw [(d.axis p k f).1,(d.axis p k f).2]
    rw [← hx,← hy] at h0
    unfold Motion.RX Motion.RY
    convert h0 using 2
    ring

lemma Wide.under (hd : Wide d) (hl : |l| ≤ 0.9676)
    (hx : 0 < x) (hm : x < rise d l) : |d.c*x+d.s*l| < 1 := by
  have hc : 0 < d.c := by linarith [hd.co]
  rw [rise,lt_div_iff₀ hc] at hm
  have h0 := mul_le_mul hd.spin hl (abs_nonneg _) (by norm_num)
  rw [← abs_mul,abs_le] at h0
  rw [abs_lt]
  constructor <;> linarith only [hm,h0,mul_pos hc hx]

def slicePoint (p : Tile) (d : Motion) (u v : ℝ) (w : ℤ) (x : ℝ) : Point :=
  let l := across d p u v w
  ((d.act p).x+(u*x-v*l)/2,(d.act p).y+(v*x+u*l)/2)

theorem slice_gap (hd : Wide d) (he : Wide e) (hp : p.Unit)
    (dis : apart (d.act p).pose (e.act q).pose 1)
    (k f : Bool) (w : ℤ) (hu : p.normalX k f = q.normalX k f)
    (hv : p.normalY k f = q.normalY k f)
    (hn : p.normalX k f*(q.x-p.x)+p.normalY k f*(q.y-p.y)=1)
    (hl : |across d p (p.normalX k f) (p.normalY k f) w| ≤ 0.9676)
    (hm : |across e q (p.normalX k f) (p.normalY k f) w| ≤ 0.9676) :
    rise d (across d p (p.normalX k f) (p.normalY k f) w) +
    rise e (-across e q (p.normalX k f) (p.normalY k f) w) ≤
    2+2*p.normalX k f*(e.dx-d.dx)+2*p.normalY k f*(e.dy-d.dy) := by
  let u := p.normalX k f
  let v := p.normalY k f
  let l := across d p u v w
  let m := across e q u v w
  let span := 2+2*u*(e.dx-d.dx)+2*v*(e.dy-d.dy)
  have unit : u^2+v^2=1 := axes_unit hp k f
  have ha : 1.8 ≤ span := by
    unfold span
    linarith only [abs_le.mp (proj1 (one_norm unit) (hd.diff he).1 (hd.diff he).2)]
  have hm' : |-m| ≤ 0.9676 := by rw [abs_neg]; exact hm
  have h1 : rise d l ≤ 1.04 := (hd.rise_bounds hl).2.1
  have h2 := (he.rise_bounds hm').2.1
  change rise d l+rise e (-m) ≤ span
  by_contra! h
  let z := (rise d l+span-rise e (-m))/2
  have h3 : 0 < z ∧ z < rise d l := by unfold z; constructor <;> linarith only [ha,h,h2]
  have h4 : 0 < span-z ∧ span-z < rise e (-m) := by unfold z; constructor <;> linarith only [ha,h,h1]
  let pt := slicePoint p d u v w z
  have h5 : u*(2*(pt.1-(d.act p).x))+v*(2*(pt.2-(d.act p).y))=z := by
    simp only [pt,slicePoint]
    linear_combination z*unit
  have h6 : u*(2*(pt.2-(d.act p).y))-v*(2*(pt.1-(d.act p).x))=l := by
    simp only [pt,slicePoint,l]
    linear_combination across d p u v w*unit
  apply dis pt (hd.in_slice k f pt hl h5 h6 (hd.under hl h3.1 h3.2))
  have h7 : |e.c*(z-span)+e.s*m| < 1 := by
    have r := he.under hm' h4.1 h4.2
    rw [show e.c*(z-span)+e.s*m = -(e.c*(span-z)+e.s*(-m)) by ring,abs_neg]
    exact r
  apply he.in_slice k f pt hm _ _ h7
  · rw [← hu,← hv]
    change u*(2*(pt.1-(e.act q).x))+v*(2*(pt.2-(e.act q).y))=z-span
    change u*(q.x-p.x)+v*(q.y-p.y)=1 at hn
    simp only [Motion.act,span] at h5 ⊢
    linarith only [h5,hn]
  · rw [← hu,← hv]
    change u*(2*(pt.2-(e.act q).y))-v*(2*(pt.1-(e.act q).x))=m
    simp only [Motion.act,l,m,across,along] at h6 ⊢
    linarith only [h6]

end
end LocalEleven
