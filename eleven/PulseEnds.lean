module
public import PulseCubic
@[expose] public section

/-!
## The two ends of the projection interval

For a prescribed sum of the two angles the test is concave in
the first angle. At the left end a cubic Bernstein test suffices.
At the other end the slope of the sine is large enough to use
a single chord.
-/
namespace ElevenPilot.Badge.Pulse
open Real Twelve Pressure
noncomputable section
set_option maxHeartbeats 2600000

def kl : ℝ := 171124/100000
def kh : ℝ := 171125/100000

def C₀ (P : ℝ) := kh*(P-3/2)
def C₁ (P ρ : ℝ) := 1-kl*lin P ρ
def C₂ (P L : ℝ) := -(kh*(P-3/2))*(1/2-L^2/24)
def C₃ (P ρ : ℝ) := kl*lin P ρ/6
def tilt (ρ V : ℝ) := V-V^3/6-ρ+min 0 ρ*V^2/2
def reach (P ρ V : ℝ) := 1/2+(P-1-V/2)*tilt ρ V
def rise (P ρ V L : ℝ) := 1-kl*reach P ρ V*(1-(L-V)^2/6)

structure Ends (P ρ V L G : ℝ) : Prop where
  nonneg : 0 ≤ V
  span : 245/1000+ρ ≤ V
  edge : V ≤ 35/100
  before : V ≤ L
  top : L ≤ 71/100
  width : intercept P ρ V ≤ 22/1000
  lin : 0 ≤ Pulse.lin P ρ
  tilt : 0 ≤ Pulse.tilt ρ V
  p₀ : C₀ P < G
  p₁ : 3*C₀ P + C₁ P ρ*L < 3*G
  p₂ : 3*C₀ P + 2*C₁ P ρ*L + C₂ P L*L^2 < 3*G
  p₃ : C₀ P + C₁ P ρ*L + C₂ P L*L^2 + C₃ P ρ*L^3 < G
  q₀ : V + kh*(22/1000) < G
  q₁ : V + kh*(22/1000) + rise P ρ V L*(L-V) < G

variable {P ρ V L G z d : ℝ}

theorem bernstein {a b c e : ℝ} (hz : 0 ≤ z) (hu : z ≤ L)
    (h₁ : a < G) (h₂ : 3*a+b*L < 3*G) (h₃ : 3*a+2*b*L+c*L^2 < 3*G)
    (h₄ : a+b*L+c*L^2+e*L^3 < G) : a+b*z+c*z^2+e*z^3 < G := by
  rcases eq_or_lt_of_le hz with he|hp
  · simpa only [←he,mul_zero,zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),
      add_zero] using h₁
  have hl := hp.trans_le hu
  have h := sub_nonneg.mpr hu
  apply lt_of_mul_lt_mul_left _ (pow_nonneg hl.le 3)
  linarith only [mul_le_mul_of_nonneg_right h₁.le (pow_nonneg h 3),
    mul_le_mul_of_nonneg_right h₂.le (mul_nonneg (pow_nonneg h 2) hz),
    mul_le_mul_of_nonneg_right h₃.le (mul_nonneg h (sq_nonneg z)),
    mul_lt_mul_of_pos_right h₄ (pow_pos hp 3)]

namespace Ends

theorem origin (h : Ends P ρ V L G) (hp : 3/2 ≤ P)
    (hz : 0 ≤ z) (hu : z ≤ L) : z-rate*cost P ρ z 0 < G := by
  have hs := small_sin hz (hu.trans h.top)
  have hc : 0 ≤ cos z := by linarith only [small_cos hz (hu.trans h.top)]
  have hh : cost P ρ z 0 = Pulse.lin P ρ * sin z - (P-3/2)*cos z := by
    unfold cost Pulse.lin
    rw [sub_zero,show H 0 = 1 by norm_num [H]]
    ring
  have he := bernstein hz hu h.p₀ h.p₁ h.p₂ h.p₃
  have ht : cos z ≤ 1-(1/2-L^2/24)*z^2 := by
    linarith only [cosine_bound hz,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz hu 2) (sq_nonneg z)]
  have h₀ : kl ≤ rate := tighter_rate.1
  have h₁ : rate ≤ kh := tighter_rate.2
  have h₂ := mul_le_mul_of_nonneg_right h₀ (mul_nonneg h.lin hs)
  have h₃ := mul_le_mul_of_nonneg_right h₁ (mul_nonneg (sub_nonneg.mpr hp) hc)
  have h₄ := mul_le_mul_of_nonneg_left ht
    (mul_nonneg (by norm_num [kh] : 0 ≤ kh) (sub_nonneg.mpr hp))
  have h₅ := mul_le_mul_of_nonneg_left (sin_ge_sub_cube hz)
    (mul_nonneg (by norm_num [kl] : 0 ≤ kl) h.lin)
  rw [hh]
  unfold C₀ C₁ C₂ C₃ at he
  linarith only [he,h₂,h₃,h₄,h₅]

theorem entry (h : Ends P ρ V L G) (hp : 3/2 ≤ P) :
    rate*(P-3/2) < G ∧ V+rate*intercept P ρ V < G := by
  have h₀ : rate ≤ kh := tighter_rate.2
  refine ⟨?_,?_⟩
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h₀ (sub_nonneg.mpr hp)) h.p₀
  · linarith only [h.q₀,mul_le_mul_of_nonneg_left h.width rate_pos.le,h₀]

theorem growing (h : Ends P ρ V L G) (hp : 3/2 ≤ P) :
    0 ≤ reach P ρ V ∧
    reach P ρ V ≤ 1/2+(P-H V)*(sin V-ρ*cos V) := by
  have hs := small_sin h.nonneg (h.before.trans h.top)
  have h₁ : P-1-V/2 ≤ P-H V := by
    unfold H
    rw [abs_of_nonneg hs]
    linarith only [sin_le h.nonneg,cos_le_one V]
  have h₂ : Pulse.tilt ρ V ≤ sin V-ρ*cos V := by
    unfold Pulse.tilt
    rcases le_total 0 ρ with hr|hr
    · rw [min_eq_left hr]
      linarith only [sin_ge_sub_cube h.nonneg,mul_le_mul_of_nonneg_left (cos_le_one V) hr]
    · rw [min_eq_right hr]
      linarith only [sin_ge_sub_cube h.nonneg,
        mul_le_mul_of_nonpos_left (one_sub_sq_div_two_le_cos (x:=V)) hr]
  have h₃ : 0 ≤ P-1-V/2 := by linarith only [hp,h.edge]
  unfold reach
  exact ⟨by linarith only [mul_nonneg h₃ h.tilt],
    by linarith only [mul_le_mul h₁ h₂ h.tilt (h₃.trans h₁)]⟩

theorem endpoint (h : Ends P ρ V L G) (hp : 3/2 ≤ P) (hz : V ≤ z) (hu : z ≤ L) :
    z-rate*cost P ρ z V < G := by
  have hh : cost P ρ z V =
      (1/2+(P-H V)*(sin V-ρ*cos V))*sin (z-V) - Pulse.width P ρ V*cos (z-V) := by
    have hc : cos z = cos V*cos (z-V) - sin V*sin (z-V) := by
      rw [←cos_add,show V+(z-V)=z by ring]
    have hs : sin z = sin V*cos (z-V) + cos V*sin (z-V) := by
      rw [←sin_add,show V+(z-V)=z by ring]
    unfold cost Pulse.width
    rw [hc,hs]
    ring
  have h₀ := sub_nonneg.mpr hz
  have h₁ : z-V ≤ L-V := by linarith only [hu]
  have h₂ : z-V ≤ 71/100 := by linarith only [hu,h.top,h.nonneg]
  have hb := small_sin h₀ h₂
  have hc : 0 ≤ cos (z-V) := by linarith only [small_cos h₀ h₂]
  have hk := (width_bound hp ρ h.nonneg (by linarith only [h.edge])).trans
    ((vertex hp ρ h.nonneg).trans h.width)
  have hs : (1-(L-V)^2/6)*(z-V) ≤ sin (z-V) := by
    linarith only [sin_ge_sub_cube h₀,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀ h₁ 2) h₀]
  have hd := affine_strict (x:=V+kh*(22/1000)) (y:=rise P ρ V L) (d:=G) h₀ h₁
    (by linarith only [h.q₀]) h.q₁
  have he := mul_le_mul (show kl ≤ rate from tighter_rate.1) (h.growing hp).2
    (h.growing hp).1 rate_pos.le
  have ht : Pulse.width P ρ V*cos (z-V) ≤ 22/1000 := by
    linarith only [mul_le_mul_of_nonneg_right hk hc,cos_le_one (z-V)]
  rw [hh]
  unfold rise at hd
  linarith only [hd,mul_le_mul_of_nonneg_left hs (mul_nonneg (by norm_num [kl] : 0 ≤ kl)
      (h.growing hp).1),mul_le_mul_of_nonneg_right he hb,
    mul_le_mul_of_nonneg_left ht rate_pos.le,show rate ≤ kh from tighter_rate.2]

end Ends
end
end ElevenPilot.Badge.Pulse
