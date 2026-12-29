module
public import BadgeBalance
import all PressureCross
import all PressureLead
@[expose] public section

/-!
## A sharper cutoff on the exceptional incoming normal

When the longitudinal coordinate is at least 0.45 the normal cannot
tilt clockwise by 45 degrees. This uses no lower bound on the other
coordinate. A large tilt would imply X ≤ (h − 0.5)² + 0.4 y where y
is the transverse wall allowance at height h.
-/
namespace ElevenPilot.Badge
open Real Twelve ElevenOuter Pressure StarterPanel
noncomputable section
set_option maxHeartbeats 2200000

private theorem barrier {h y : ℝ} (hl : 4/5 ≤ h) (hu : h ≤ 1157/1000)
    (hw : (h+1)^2+(y+1/2)^2 ≤ (1107/500)^2) :
    (h-1/2)^2+2/5*y < 45/100 := by
  rcases le_total h (94/100) with h₀|h₀
  · linarith only [hw,mul_nonneg
      (show 0 ≤ h-75/100 by linarith only [hl]) (sub_nonneg.mpr h₀),
      sq_nonneg (h+1-2776/1000*(69/100)),sq_nonneg (y+1/2-2776/1000*(2/5))]
  rcases le_total h (103/100) with h₁|h₁
  · linarith only [hw,mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr h₁),
      sq_nonneg (h+1-2110/1000*(97/100)),sq_nonneg (y+1/2-2110/1000*(2/5))]
  · linarith only [hw,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hu),
      sq_nonneg (h+1-1768/1000*(1187/1000)),sq_nonneg (y+1/2-1768/1000*(2/5))]

private theorem projected {p k X c s h : ℝ}
    (hp : 0 ≤ p) (hk : 0 ≤ k) (hu : s ≤ 1) (hcs : c ≤ s)
    (hs : 0 ≤ s) (h₁ : s^2+c^2=1)
    (hx : X=p*c+k*s) (hy : h=p+(|c|+|s|)/2) :
    X ≤ (h-1/2)^2+k := by
  rcases le_total c 0 with hn|hn
  · linarith only [hx,mul_nonpos_of_nonneg_of_nonpos hp hn,
      mul_le_of_le_one_right hk hu,sq_nonneg (h-1/2)]
  have hc : c ≤ 4/5 := by nlinarith only [hcs,h₁,hn,hs]
  have hl : 1-c/2 ≤ s := by
    nlinarith only [h₁,hs,hc,mul_nonneg hn (sub_nonneg.mpr hc)]
  have h₂ : p ≤ h-1/2-c/4 := by
    rw [abs_of_nonneg hn,abs_of_nonneg hs] at hy
    linarith only [hy,hl]
  linarith only [hx,mul_le_mul_of_nonneg_right h₂ hn,mul_le_of_le_one_right hk hu,
    sq_nonneg (h-1/2-c/2)]

theorem tilt {o : Square} {X Y v a h : ℝ}
    (hX : 45/100 ≤ X) (hY : Y ≤ 3/10)
    (ht : h = X*cos v+Y*sin v+(|cos v|+|sin v|)/2)
    (ho : Normalized o) (oo : ¬Inner o) (hf : o.far ≤ R^2)
    (hi : Incoming o a h) (hl : -1/2 < h) (hu : h ≤ 1157/1000)
    (ha : v-beta X Y ≤ direction o-a) : v < π/4 := by
  by_contra! hv
  have hx : 0 < X := by linarith only [hX]
  obtain ⟨d,hd,hc,hs⟩ := Pressure.polar (y:=Y) hx
  have hd' : 45/100 ≤ d := by
    linarith only [hX,hc,mul_le_of_le_one_right hd (cos_le_one (beta X Y))]
  have hb : beta X Y ≤ π/4 := by
    rw [beta,←arctan_one]
    exact arctan_mono ((div_le_iff₀ hx).mpr (by linarith only [hX,hY]))
  have he : 0 ≤ v-beta X Y := by linarith only [hv,hb]
  obtain ⟨y,hy,hw,hj,hk⟩ := Pressure.offset ho oo hf hi hl hu he ha
  let p := X*cos v+Y*sin v
  let k := X*sin v-Y*cos v
  have hpr : p=d*cos (v-beta X Y) := by
    rw [cos_sub];unfold p;linear_combination -cos v*hc-sin v*hs
  have hkr : k=d*sin (v-beta X Y) := by
    rw [sin_sub];unfold k;linear_combination -sin v*hc+cos v*hs
  have h₀ := StarterPanel.arm_sound ho oo hf hi hl (t:=-50000000)
    (by push_cast;linarith only [hl]) (k:=2880) (by decide)
  rw [quarter] at h₀
  have e₁ : v-beta X Y ≤ π/2 := by linarith only [ha,(abs_le.mp h₀).1]
  have hv' : v ≤ π := by linarith only [hb,e₁,pi_pos]
  have hcos := cos_nonneg_of_mem_Icc (show v-beta X Y ∈ Set.Icc (-(π/2)) (π/2)
    from ⟨by linarith only [he,pi_pos],e₁⟩)
  have hp : p+1/2 ≤ h := by unfold p;linarith only [ht,tax_min v]
  have hm : 4/5 ≤ h := by linarith only [hp,hpr,hj,mul_le_mul_of_nonneg_right hd' hcos]
  have hp' : 0 ≤ p := (mul_nonneg hd hcos).trans hpr.ge
  have hk' : 0 ≤ k := by
    rw [hkr]
    exact mul_nonneg hd (sin_nonneg_of_nonneg_of_le_pi he (by linarith only [e₁,pi_pos]))
  have hcap : k ≤ 2/5*y := by
    apply (mul_le_mul_iff_right₀ (show 0 < h+1/2 by linarith only [hm])).mp
    have hn : (h+1/2)*k ≤ y*p := by
      rw [hkr,hpr]
      linarith only [mul_le_mul_of_nonneg_left hk hd]
    linarith only [hn,mul_le_mul_of_nonneg_left
      (show p ≤ 2/5*(h+1/2) by linarith only [hu,hp]) hy]
  have hcs : cos v ≤ sin v := by
    have h₂ := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ v-π/4 by linarith)
      (by linarith [pi_pos])
    rw [sin_sub,cos_pi_div_four,sin_pi_div_four] at h₂
    exact (mul_le_mul_iff_left₀ (show 0 < √2/2 by positivity)).mp (by linarith only [h₂])
  have hx' : X=p*cos v+k*sin v := by
    unfold p k
    linear_combination -X*sin_sq_add_cos_sq v
  have hp₀ := projected hp' hk' (sin_le_one v) hcs
    (sin_nonneg_of_nonneg_of_le_pi (by linarith only [hv,pi_pos]) hv')
    (sin_sq_add_cos_sq v) hx' ht
  linarith only [hp₀,hcap,barrier hm hu hw,hX]

end
end ElevenPilot.Badge
