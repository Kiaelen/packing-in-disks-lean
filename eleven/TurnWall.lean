module
public import TurnBase

@[expose] public section

/-!
# Pushing along the sum of inward normals

At a maximum, both support inequalities are equalities. If wall slack
remains, translating by a small positive multiple of the sum of the
inward normals improves both sides without changing the turn.
-/
namespace ElevenPilot.Turn
open Real ElevenOuter Filter Topology
noncomputable section
set_option maxHeartbeats 1400000

private theorem angle_ok {a x y : ℝ} (ha : |a| ≤ π)
    (h : -1157/1000 ≤ support x y a) (hx : 2/3 < x) (hy : x ≤ y) :
    -(π/2) < a := by
  by_contra! hn
  have hc : cos a ≤ 0 := by
    have z := cos_le_cos_of_nonneg_of_le_pi (x:=π/2) (y:=-a)
      (by linarith [pi_pos]) (by linarith [(abs_le.mp ha).1]) (by linarith)
    rwa [cos_neg,cos_pi_div_two] at z
  have hs : sin a ≤ 0 := by
    have z := sin_nonneg_of_nonneg_of_le_pi (x:=-a)
      (by linarith [pi_pos]) (by linarith [(abs_le.mp ha).1])
    rw [sin_neg] at z
    linarith
  have ht := tax_min a
  rw [abs_of_nonpos hc,abs_of_nonpos hs] at ht
  have h' := mul_le_mul_of_nonneg_left (show cos a+sin a ≤ -1 by linarith) (by linarith : 0 ≤ x)
  unfold support at h
  linarith only [h,h',hx,tax_min a,mul_le_mul_of_nonpos_right hy hs]

theorem support_neg_neg (x y a : ℝ) : support x (-y) (-a) = support x y a := by
  simp only [support,cos_neg,sin_neg,neg_mul_neg,abs_neg]

theorem no_slack {R t w x y α γ X Y : ℝ} (l : Level R t w)
    (ha : |α| ≤ π) (hg : |γ| ≤ π) (b : Best R t w x y α γ)
    (hx : 2/3 < X) (hy : -X < Y) (hn : 1 ≤ X^2+Y^2)
    (hr : (X+1/2)^2+(|Y|+1/2)^2 ≤ R^2)
    (ht : t ≤ support X Y α) (hw : w ≤ support X (-Y) γ)
    (hstrict : t+w < support X Y α+support X (-Y) γ) : False := by
  rcases le_total Y X with hxy|hxy
  · have h' : Allowed R t w X Y α γ :=
      ⟨abs_le.mpr ⟨hy.le,hxy⟩,hn,hr,ha,hg,ht,hw⟩
    linarith only [hstrict,(tight l h' b).1,(tight l h' b).2]
  have hα := angle_ok ha (l.tl.trans ht) hx hxy
  have hγ : γ < π/2 := by
    have z := angle_ok (a:=-γ) (x:=X) (y:=Y) (by rwa [abs_neg])
      (by rw [← support_neg_neg X Y (-γ),neg_neg]; exact l.wl.trans hw) hx hxy
    linarith only [z]
  have ht' : support Y (-X) (α-π/2) = support X Y α := by
    simp only [support,cos_sub_pi_div_two,sin_sub_pi_div_two,neg_mul_neg,abs_neg]
    ring
  have hw' : support Y (- -X) (γ+π/2) = support X (-Y) γ := by
    simp only [support,cos_add_pi_div_two,sin_add_pi_div_two,abs_neg]
    ring
  have h' : Allowed R t w Y (-X) (α-π/2) (γ+π/2) := by
    refine ⟨by rw [abs_neg,abs_of_pos (by linarith : 0 < X)]; exact hxy,
      by rw [neg_sq,add_comm]; exact hn,?_,?_,?_,by rw [ht']; exact ht,by rw [hw']; exact hw⟩
    · rw [abs_of_pos (by linarith : 0 < Y)] at hr
      rwa [abs_neg,abs_of_pos (by linarith : 0 < X),add_comm]
    · exact abs_le.mpr ⟨by linarith,by linarith [(abs_le.mp ha).2,pi_pos]⟩
    · exact abs_le.mpr ⟨by linarith [(abs_le.mp hg).1,pi_pos],by linarith⟩
  have b' : Best R t w Y (-X) (α-π/2) (γ+π/2) := by
    intro i j a g p
    linarith only [b p]
  linarith only [hstrict,(tight l h' b').1,(tight l h' b').2,ht',hw']

theorem wall_nonnegative {R t w x y α γ : ℝ} (l : Level R t w)
    (h : Allowed R t w x y α γ) (b : Best R t w x y α γ)
    (hy : 0 ≤ y) : (x+1/2)^2+(|y|+1/2)^2 = R^2 := by
  by_contra hne
  have hr := lt_of_le_of_ne h.2.2.1 hne
  have ht := h.2.2.2.2.2.1
  have hw := h.2.2.2.2.2.2
  have hx := x_min h.1 h.2.1
  have hc : 0 < 1+cos (α+γ) := by
    have z := cos_lt_cos_of_nonneg_of_le_pi (b.nonneg l h) le_rfl (h.ranges l).2.2.2.2
    rw [cos_pi] at z
    linarith only [z]
  let u := cos α+cos γ
  let v := sin α-sin γ
  let X := fun e : ℝ => x+e*u
  let Y := fun e : ℝ => y+e*v
  have hd : 0 < x*u+y*v := by
    unfold u v
    unfold support at ht hw
    linarith only [ht,hw,l.pos,tax_min α,tax_min γ]
  have fx : ∀ᶠ e in 𝓝 (0:ℝ), 2/3 < X e :=
    continuousAt_const.eventually_lt (f:=fun _ => 2/3) (g:=X)
      (by unfold X; fun_prop) (by unfold X; norm_num; linarith only [hx])
  have fy : ∀ᶠ e in 𝓝 (0:ℝ), -X e < Y e :=
    ContinuousAt.eventually_lt (f:=fun e => -X e) (g:=Y)
      (by unfold X; fun_prop) (by unfold Y; fun_prop)
      (by unfold Y X; norm_num; linarith only [hx,hy])
  have fr : ∀ᶠ e in 𝓝 (0:ℝ), (X e+1/2)^2+(|Y e|+1/2)^2 < R^2 :=
    ContinuousAt.eventually_lt (f:=fun e => (X e+1/2)^2+(|Y e|+1/2)^2) (g:=fun _ => R^2)
      (by unfold X Y; fun_prop) continuousAt_const (by simpa only [X,Y,zero_mul,add_zero] using hr)
  obtain ⟨e,he,hx',hy',hr'⟩ := (fx.and (fy.and fr)).exists_gt
  have ht' : t < support (X e) (Y e) α := by
    apply lt_of_le_of_lt ht
    have z : support (X e) (Y e) α = support x y α + e*(1+cos (α+γ)) := by
      unfold X Y u v support
      rw [cos_add]
      linear_combination e * sin_sq_add_cos_sq α
    rw [z]
    exact lt_add_of_pos_right _ (mul_pos he hc)
  have hw' : w < support (X e) (-Y e) γ := by
    apply lt_of_le_of_lt hw
    have z : support (X e) (-Y e) γ = support x (-y) γ + e*(1+cos (α+γ)) := by
      unfold X Y u v support
      rw [cos_add]
      linear_combination e * sin_sq_add_cos_sq γ
    rw [z]
    exact lt_add_of_pos_right _ (mul_pos he hc)
  apply no_slack l h.2.2.2.1 h.2.2.2.2.1 b hx' hy' _ hr'.le ht'.le hw'.le (add_lt_add ht' hw')
  · unfold X Y
    linarith only [h.2.1,mul_pos he hd,sq_nonneg (e*u),sq_nonneg (e*v)]

theorem wall {R t w x y α γ : ℝ} (l : Level R t w)
    (h : Allowed R t w x y α γ) (b : Best R t w x y α γ) :
    (x+1/2)^2+(|y|+1/2)^2 = R^2 := by
  rcases le_total 0 y with hy|hy
  · exact wall_nonnegative l h b hy
  · simpa only [abs_neg] using wall_nonnegative l.flip h.flip b.flip (neg_nonneg.mpr hy)

end
end ElevenPilot.Turn
