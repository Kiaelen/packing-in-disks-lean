module
public import BadgeTilt
import all PressureCross
import all PressureLead
@[expose] public section

/-! ## Wall allowance versus the angle of the last normal -/
namespace ElevenPilot.Badge
open Real Twelve ElevenOuter Pressure StarterPanel
noncomputable section
set_option maxHeartbeats 2600000

private theorem expense {p k h y X c s : ℝ}
    (hc : s ≤ c) (hs : 0 ≤ s) (hh : s^2+c^2=1)
    (hp : 0 ≤ p) (hv : h=p+(c+s)/2) (hx : X=p*c+k*s) (hX : 45/100 ≤ X)
    (hy : 0 ≤ y) (hy' : (h+1)^2+(y+1/2)^2 ≤ (1107/500)^2)
    (hb : (h+1/2)*k ≤ y*p) :
    s < 43/100 ∧ X ≤ (1157/1000-(c+s)/2)*c := by
  have hc₀ : 7/10 ≤ c := by nlinarith only [hh,hc,hs]
  have hs₀ : s ≤ 71/100 := by nlinarith only [hh,hc,hs]
  have hc₁ : 0 ≤ c := hs.trans hc
  have ht : 1 ≤ c+s := by nlinarith only [hh,hs,hc₁]
  have hl : 1/2 ≤ h := by linarith only [hv,hp,ht]
  have hl' : 0 < h+1/2 := by linarith only [hl]
  have hu : h+23/100*y ≤ 1157/1000 := by
    linarith only [hy',hy,sq_nonneg (h+1-2157/1000),sq_nonneg y]
  have large : 43/100 ≤ s → False := by
    intro h₀
    have ht' : 133/100 ≤ c+s := by
      have h₁ : c ≤ 904/1000 := by nlinarith only [hh,h₀]
      have h₂ := sq_le_sq₀ (sub_nonneg.mpr hc) (by norm_num : (0:ℝ) ≤ 474/1000)
      nlinarith only [ht,hh,h₂.mpr (by linarith only [h₁,h₀])]
    have hk : k ≤ 31/100*y := by
      apply (mul_le_mul_iff_right₀ hl').mp
      linarith only [hb,mul_le_mul_of_nonneg_left
        (show p ≤ 31/100*(h+1/2) by linarith only [hv,hu,hy,ht']) hy]
    have ht'' := mul_le_mul_of_nonneg_right hk hs
    rcases le_total s (57/100) with h₁|h₁
    · have a : 81/100 ≤ c := by nlinarith only [hh,h₁,hs,hc₁]
      have b : c ≤ 904/1000 := by nlinarith only [hh,h₀]
      linarith only [hx,hX,ht'',mul_le_mul_of_nonneg_left
        (show 31/100*s ≤ 23/100*c by linarith only [h₁,a]) hy,b,
        mul_le_mul_of_nonneg_right (show p+23/100*y ≤ 1157/1000-(133/100)/2
          by linarith only [hu,hv,ht']) hc₁]
    · have a : c ≤ 83/100 := by nlinarith only [hh,h₁]
      have b : 138/100 ≤ c+s := by
        have h₂ := sq_le_sq₀ (sub_nonneg.mpr hc) (by norm_num : (0:ℝ) ≤ 26/100)
        nlinarith only [ht,hh,h₂.mpr (by linarith only [a,h₁])]
      have d : y ≤ 1 := by nlinarith only [hy',hy,hv,hp,b]
      linarith only [hx,hX,ht'',a,d,mul_le_mul_of_nonneg_left
        (show 31/100*s-23/100*c ≤ 60/1000 by linarith only [hs₀,hc₀]) hy,
        mul_le_mul_of_nonneg_right (show p+23/100*y ≤ 1157/1000-(138/100)/2
          by linarith only [hu,hv,b]) hc₁]
  have hs' := lt_of_not_ge large
  have hc₂ : 9/10 ≤ c := by nlinarith only [hh,hs',hs,hc₁]
  have hk : k ≤ 2/5*y := by
    apply (mul_le_mul_iff_right₀ hl').mp
    linarith only [hb,mul_le_mul_of_nonneg_left
      (show p ≤ 2/5*(h+1/2) by linarith only [hv,hu,hy,ht]) hy]
  refine ⟨hs',?_⟩
  linarith only [hx,mul_le_mul_of_nonneg_right hk hs,
    mul_le_mul_of_nonneg_left (show 2/5*s ≤ 23/100*c by linarith only [hs',hc₂]) hy,
    mul_le_mul_of_nonneg_right (show p+23/100*y ≤ 1157/1000-(c+s)/2
      by linarith only [hv,hu]) hc₁]

theorem tilt_projection {o : Square} {X Y v a h : ℝ}
    (hX : 45/100 ≤ X) (hY : Y ≤ 3/10) (hv : 0 ≤ v)
    (ht : h = X*cos v+Y*sin v+(|cos v|+|sin v|)/2)
    (ho : Normalized o) (oo : ¬Inner o) (hf : o.far ≤ R^2)
    (hi : Incoming o a h) (hl : -1/2 < h) (hu : h ≤ 1157/1000)
    (ha : v-beta X Y ≤ direction o-a) :
    v ≤ 45/100 ∧ X ≤ (1157/1000-(cos v+sin v)/2)*cos v := by
  have hv' := tilt hX hY ht ho oo hf hi hl hu ha
  have hv₁ : v ≤ π/2 := by linarith only [hv',pi_pos]
  have hc := cos_nonneg_of_mem_Icc (show v ∈ Set.Icc (-(π/2)) (π/2)
    from ⟨by linarith only [hv,pi_pos],hv₁⟩)
  have hs := sin_nonneg_of_nonneg_of_le_pi hv (by linarith only [hv₁,pi_pos])
  have hcs : sin v ≤ cos v := by
    have h₂ := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ π/4-v by linarith)
      (by linarith [pi_pos])
    rw [sin_sub,cos_pi_div_four,sin_pi_div_four] at h₂
    exact (mul_le_mul_iff_left₀ (show 0 < √2/2 by positivity)).mp (by linarith only [h₂])
  have hs₀ (h₁ : sin v < 43/100) : v ≤ 45/100 := by
    by_contra! e
    have h₂ := sin_le_sin_of_le_of_le_pi_div_two (by linarith only [pi_pos]) hv₁ e.le
    linarith only [h₁,h₂,sin_ge_sub_cube (show (0:ℝ) ≤ 45/100 by norm_num)]
  let p := X*cos v+Y*sin v
  let k := X*sin v-Y*cos v
  have hx : X=p*cos v+k*sin v := by
    unfold p k
    linear_combination -X*sin_sq_add_cos_sq v
  rw [abs_of_nonneg hc,abs_of_nonneg hs] at ht
  rcases le_total (v-beta X Y) 0 with he|he
  · have hn : k ≤ 0 := by
      obtain ⟨d,hd,hx',hy⟩ := Pressure.polar (y:=Y) (show 0 < X by linarith only [hX])
      have h₁ := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ -(v-beta X Y) by linarith only [he])
        (by linarith only [arctan_lt_pi_div_two (Y/X),hv,pi_pos,show beta X Y=arctan (Y/X) by rfl])
      rw [sin_neg,sin_sub] at h₁
      unfold k
      linarith only [mul_nonneg hd h₁,congrArg (fun z => z*sin v) hx',
        congrArg (fun z => z*cos v) hy]
    have b : X ≤ (1157/1000-(cos v+sin v)/2)*cos v := by
      have hp : p ≤ 1157/1000-(cos v+sin v)/2 := by unfold p;linarith only [ht,hu]
      linarith only [hx,mul_le_mul_of_nonneg_right hp hc,mul_nonpos_of_nonpos_of_nonneg hn hs]
    refine ⟨hs₀ ?_,b⟩
    by_contra! h₁
    have a : cos v ≤ 904/1000 := by nlinarith only [sin_sq_add_cos_sq v,h₁]
    have h₂ := sq_le_sq₀ (sub_nonneg.mpr hcs) (by norm_num : (0:ℝ) ≤ 474/1000)
    have h₃ : 133/100 ≤ cos v+sin v := by
      nlinarith only [hc,hs,sin_sq_add_cos_sq v,h₂.mpr (by linarith only [a,h₁])]
    linarith only [b,hX,a,mul_le_mul_of_nonneg_right h₃ hc]
  obtain ⟨d,hd,hx',hy⟩ := Pressure.polar (y:=Y) (show 0 < X by linarith only [hX])
  obtain ⟨y,hy',hw,hj,hk⟩ := Pressure.offset ho oo hf hi hl hu he ha
  have hpr : p=d*cos (v-beta X Y) := by
    rw [cos_sub];unfold p;linear_combination -cos v*hx'-sin v*hy
  have hkr : k=d*sin (v-beta X Y) := by
    rw [sin_sub];unfold k;linear_combination -sin v*hx'+cos v*hy
  have hp : 0 ≤ p := by
    rw [hpr]
    exact mul_nonneg hd (by linarith only [hj,hl])
  have hi' : (h+1/2)*k ≤ y*p := by
    rw [hkr,hpr]
    linarith only [mul_le_mul_of_nonneg_left hk hd]
  have hz := expense hcs hs (sin_sq_add_cos_sq v) hp ht hx hX hy' hw hi'
  exact ⟨hs₀ hz.1,hz.2⟩

end
end ElevenPilot.Badge
