module
public import PressureTariff
public import ThreeBoxes
@[expose] public section

/-! ## Coupling the price of two nominal axes by separation -/
namespace ElevenPilot.Pressure
open Real Twelve
noncomputable section
set_option maxHeartbeats 1500000

def face (q : Square) (b : Bool) := if b then Twelve.Three.turn q else q
def axis (b : Bool) : ℝ := if b then π/2 else 0

theorem face_angle (q : Square) (b : Bool) : (face q b).θ=q.θ-axis b := by
  cases b <;> simp [face,axis,Three.turn]

theorem face_inside (q : Square) (b : Bool) (p : Point) : (face q b).inside p ↔ q.inside p := by
  cases b
  · rfl
  · exact Three.turn_inside q p

structure Regular (q : Square) : Prop where
  x : 1/5 ≤ q.a
  y : 9/100 ≤ q.b
  X : q.a ≤ 658/1000
  Y : q.b ≤ 658/1000
  sum : 3/4 ≤ q.a+q.b ∨ 3/10 ≤ q.a ∧ 3/10 ≤ q.b

private theorem sine_packet {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ π/4) :
    89/100*v ≤ sin v ∧ 47/100*v^2 ≤ 1-cos v ∧
    587/1000*v ≤ 59/100*sin v+16/100*(1-cos v) := by
  have hu : v ≤ 786/1000 := by linarith only [hv',pi_lt_d20]
  have hl := sin_ge_sub_cube hv
  have hk := sin_ge_sub_cube (show 0 ≤ v/2 by positivity)
  have hsq := pow_le_pow_left₀ hv hu 2
  have hv₂ := mul_le_mul_of_nonneg_right hsq hv
  have h₁ : 485/1000*v ≤ sin (v/2) := by linarith only [hk,hv₂,hv]
  have h₂ : 47/100*v^2 ≤ 1-cos v := by
    have h₃ := sin_sq_eq_half_sub (v/2)
    rw [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)] at h₃
    linarith only [h₃,sq_nonneg v,pow_le_pow_left₀ (show 0 ≤ 485/1000*v by positivity) h₁ 2]
  refine ⟨by linarith only [hl,hv₂,hv],h₂,?_⟩
  linarith only [hl,h₂,hv,mul_le_mul_of_nonneg_right hu (sq_nonneg v),
    mul_le_mul_of_nonneg_right hu hv]

private theorem deficit {q : Square} {v : ℝ} (hq : Regular q) (hv : 0 ≤ v) (hv' : v ≤ π/4) :
    587/1000*v ≤ (q.b+1/2)*sin v+(q.a-1/2)*(1-cos v) := by
  obtain ⟨h₁,_,h₃⟩ := sine_packet hv hv'
  have he := sin_nonneg_of_nonneg_of_le_pi hv (by linarith only [hv',pi_pos])
  have hc := sub_nonneg.mpr (cos_le_one v)
  rcases hq.sum with hs|⟨hx,hy⟩
  · have h₄ : 0 ≤ sin v-(1-cos v) := by
      have ht := tax_min v
      rw [abs_of_nonneg he,abs_of_nonneg (show 0 ≤ cos v from cos_nonneg_of_mem_Icc
        ⟨by linarith only [hv,pi_pos],by linarith only [hv',pi_pos]⟩)] at ht
      linarith only [ht]
    linarith only [h₃,mul_le_mul_of_nonneg_right hs hc,mul_le_mul_of_nonneg_right hq.y h₄]
  · have h₄ : v ≤ 4/5 := by linarith only [hv',pi_lt_d20]
    linarith only [hv,h₁,mul_le_mul_of_nonneg_right hy he,mul_le_mul_of_nonneg_right hx hc,
      one_sub_sq_div_two_le_cos (x:=v),mul_le_mul_of_nonneg_right h₄ hv]

private theorem radial {q t : Square} {e : ℝ} (ht : Regular t)
    (he : |e| ≤ π/4)
    (hh : (1+cos e+|sin e|)/2 ≤ q.a+cos e*t.a+sin e*t.b) :
    0 ≤ e+rate*(q.a+t.a-1) := by
  rcases le_total 0 e with hv|hv
  · have hv' : e ≤ π/4 := (abs_le.mp he).2
    have hs := sin_nonneg_of_nonneg_of_le_pi hv (by linarith only [hv',pi_pos])
    rw [abs_of_nonneg hs] at hh
    have h₁ := abs_cos_sub_cos_le e 0
    rw [cos_zero,sub_zero,abs_of_nonneg hv] at h₁
    have h₂ : -(458/1000)*e ≤ q.a+t.a-1 := by
      linarith only [hh,(abs_le.mp h₁).1,sin_le hv,
        mul_le_mul_of_nonneg_right ht.Y hs,
        mul_le_mul_of_nonneg_right ht.x (sub_nonneg.mpr (cos_le_one e))]
    linarith only [hv,mul_le_mul_of_nonneg_right rate_bounds.2 hv,
      mul_le_mul_of_nonneg_left h₂ rate_pos.le]
  · have hn : 0 ≤ -e := by linarith only [hv]
    have hv' : -e ≤ π/4 := by linarith only [(abs_le.mp he).1]
    have hf := deficit ht hn hv'
    rw [sin_neg,cos_neg] at hf
    have h₂ : 587/1000*(-e) ≤ q.a+t.a-1 := by
      linarith only [hh,hf,neg_le_abs (sin e)]
    linarith only [hn,mul_le_mul_of_nonneg_right rate_bounds.1 hn,
      mul_le_mul_of_nonneg_left h₂ rate_pos.le]

private theorem axis_bounds {q t : Square} {c s : ℝ}
    (hq : Regular q) (ht : Regular t)
    (hc : 7/10 ≤ c) (hc' : c ≤ 1) (hs : |s| ≤ 1)
    (h₀ : 1 ≤ c+|s|) :
    -(1+c+|s|)/2 < q.a+c*t.a+s*t.b ∧ |q.b+s*t.a-c*t.b| < (1+c+|s|)/2 := by
  have h₁ : |s*t.b| ≤ |s| * (658/1000) := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ t.b by linarith only [ht.y])]
    exact mul_le_mul_of_nonneg_left ht.Y (abs_nonneg s)
  have h₂ : |s*t.a| ≤ |s| * (658/1000) := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ t.a by linarith only [ht.x])]
    exact mul_le_mul_of_nonneg_left ht.X (abs_nonneg s)
  have hn : 0 ≤ c := by linarith only [hc]
  obtain ⟨ha,hb⟩ := abs_le.mp h₂
  refine ⟨?_,abs_lt.mpr ⟨?_,?_⟩⟩
  · linarith only [hq.x,h₀,(abs_le.mp h₁).1,hs,mul_le_mul_of_nonneg_left ht.x hn,hc]
  · linarith only [hq.y,ha,hc',hs,mul_le_mul_of_nonneg_left ht.Y hn]
  · linarith only [hq.Y,hb,hc,hs,mul_le_mul_of_nonneg_left ht.y hn]

theorem sat_price_base {q t : Square}
    (hd : ∀ p, q.inside p → ¬(mirror t).inside p)
    (hq : Regular q) (ht : Regular t)
    (ha : |(mirror t).θ-q.θ-π| ≤ π/4) :
    π ≤ (mirror t).θ-q.θ+rate*(q.a+t.a-1) := by
  let e := (mirror t).θ-q.θ-π
  have he : |e| ≤ π/4 := ha
  have hc : 7/10 ≤ cos e := by
    have h₁ := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg e) (by linarith [pi_pos]) he
    rw [cos_abs,cos_pi_div_four] at h₁
    have h₂ : 14/10 ≤ √2 := by nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),sqrt_nonneg 2]
    linarith only [h₁,h₂]
  have h₀ : 1 ≤ cos e+|sin e| := by
    have h₁ := tax_min e
    rwa [abs_of_nonneg (show 0 ≤ cos e by linarith only [hc])] at h₁
  obtain ⟨h₁,h₂⟩ := axis_bounds hq ht hc (cos_le_one e) (abs_sin_le_one e) h₀
  obtain ⟨h₃,h₄⟩ := axis_bounds ht hq hc (cos_le_one e) (abs_sin_le_one e) h₀
  have hh := Three.sat hd
  dsimp only at hh
  rw [show (mirror t).θ-q.θ=e+π by unfold e; ring,cos_add_pi,sin_add_pi,abs_neg,abs_neg,
    abs_of_nonneg (show 0 ≤ cos e by linarith only [hc])] at hh
  change (1+cos e+|sin e|)/2 ≤ |(-cos e)*t.a-(-sin e)*(-t.b)-q.a| ∨
    (1+cos e+|sin e|)/2 ≤ |(-sin e)*t.a+(-cos e)*(-t.b)-q.b| ∨
    (1+cos e+|sin e|)/2 ≤ |t.a-(-cos e)*q.a-(-sin e)*q.b| ∨
    (1+cos e+|sin e|)/2 ≤ |-t.b+(-sin e)*q.a-(-cos e)*q.b| at hh
  have target : 0 ≤ e+rate*(q.a+t.a-1) := by
    rcases hh with hh|hh|hh|hh
    · apply radial ht he
      rcases le_abs.mp hh with hh|hh <;> linarith only [hh,h₁]
    · rcases le_abs.mp hh with hh|hh <;> linarith only [hh,abs_lt.mp h₂]
    · rw [add_comm q.a t.a]
      apply radial hq he
      rcases le_abs.mp hh with hh|hh <;> linarith only [hh,h₃]
    · rcases le_abs.mp hh with hh|hh <;> linarith only [hh,abs_lt.mp h₄]
  unfold e at target
  linarith only [target]

theorem sat_price {q t : Square} {b c : Bool}
    (hd : ∀ p, q.inside p → ¬t.inside p) (hq : Regular (face q b))
    (ht : Regular (face (mirror t) c)) (ha : |t.θ-q.θ+axis b+axis c-π| ≤ π/4) :
    π ≤ t.θ-q.θ+axis b+axis c+rate*((face q b).a+(face (mirror t) c).a-1) := by
  let v := face (mirror t) c
  have h₁ : (mirror v).θ-(face q b).θ=t.θ-q.θ+axis b+axis c := by
    change -v.θ-_ = _
    unfold v
    rw [face_angle,face_angle]
    simp only [mirror]
    ring
  have h₂ : ∀ p, (face q b).inside p → ¬(mirror v).inside p := by
    intro p hp hv
    rw [mirror_inside,show v=face (mirror t) c by rfl,face_inside,mirror_inside] at hv
    simp only [neg_neg,Prod.mk.eta] at hv
    exact hd p ((face_inside q b p).mp hp) hv
  rw [←h₁] at ha ⊢
  exact sat_price_base h₂ hq ht ha

end
end ElevenPilot.Pressure
