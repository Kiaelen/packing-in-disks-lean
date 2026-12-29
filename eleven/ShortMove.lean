module
public import ShortOffsets

@[expose] public section

/-! ## A one-sided translation bound at the last outer square -/
namespace ElevenPilot.Short.Align
open Real Twelve Pressure StarterPanel
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192

variable {Q S G : Square} {d e p : ℝ}

theorem tangent (w : inWall G) : G.a-15237705/10^7+4435/10000*(G.b-397530/10^6) ≤ 0 := by
  by_contra! h
  have a : 0 ≤ (15237705:ℝ)/10^7+1/2+4435/10000*(397530/10^6+1/2) := by norm_num
  have k : 15237705/10^7+1/2+4435/10000*(397530/10^6+1/2) <
      G.a+1/2+4435/10000*(|G.b|+1/2) := by linarith only [h,le_abs_self G.b]
  have z := pow_lt_pow_left₀ k a (by decide : 2≠0)
  unfold inWall at w
  linarith only [z,w,sq_nonneg (4435/10000*(G.a+1/2)-(|G.b|+1/2))]

def Radial (G Q : Square) (d : ℝ) :=
  1+Q.a-G.a ≤ (Q.a+1/2)*(1-cos d)+Q.b*sin d-|sin d|/2 ∨
  1+Q.a-G.a ≤ (G.a-1/2)*(cos d-1)+G.b*sin d-|sin d|/2

private theorem radial (z : Boost.Ends Q S e) (k : Q.b<45/100)
    (h : Window G S p) (t : d=Q.θ-G.θ)
    (sep : ∀ w, G.inside w → ¬Q.inside w)
    (l : -(67/1000)≤d) (u : d≤25/100) : Radial G Q d := by
  have ga : 15/10≤G.a := by linarith only [h.x.1]
  have gb : 15/10≤G.a ∧ G.a≤153/100 := by exact ⟨ga,by linarith only [h.x.2]⟩
  have gy : 38/100≤G.b ∧ G.b≤40/100 := by
    exact ⟨by linarith only [h.y.1],by linarith only [h.y.2]⟩
  have co : 96/100≤cos d := by
    nlinarith only [one_sub_sq_div_two_le_cos (x:=d),
      mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr u),u]
  have cp : 0≤cos d := by linarith only [co]
  have sg : -67/1000≤sin d ∧ sin d≤25/100 := by
    rcases le_total 0 d with a|a
    · exact ⟨by linarith only [sin_nonneg_of_nonneg_of_le_pi a (by linarith only [u,pi_gt_three])],
        (sin_le a).trans u⟩
    have sn := sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr a)
      (by linarith only [l,pi_gt_three])
    have sl := sin_le (neg_nonneg.mpr a)
    rw [sin_neg] at sn sl
    exact ⟨by linarith only [sl,l],by linarith only [sn]⟩
  have bound {x y : ℝ} (hx : 0≤x) (hy : x≤y) :
      -67/1000*y≤sin d*x ∧ sin d*x≤25/100*y :=
    ⟨by linarith only [mul_le_mul_of_nonneg_right sg.1 hx,hy],
      by linarith only [mul_le_mul_of_nonneg_right sg.2 hx,hy]⟩
  have cb {x y : ℝ} (hx : 0≤x) (hy : x≤y) :
      0≤cos d*x ∧ cos d*x≤y :=
    ⟨mul_nonneg cp hx,(mul_le_of_le_one_left hx (cos_le_one d)).trans hy⟩
  have xq : 0≤Q.a := by linarith only [z.start.x]
  have yq : 0≤Q.b := by linarith only [z.start.y]
  have xg : 0≤G.a := by linarith only [ga]
  have yg : 0≤G.b := by linarith only [gy.1]
  have v := Three.sat sep
  have m := tax_min d
  dsimp only at v
  rw [←t,abs_of_nonneg cp] at v
  rw [abs_of_nonneg cp] at m
  rcases v with v|v|v|v
  · rcases le_abs.mp v with v|v
    · linarith only [v,m,ga,(cb xq z.start.X).2,(bound yq k.le).1]
    · exact .inl (by linarith only [v])
  · rcases le_abs.mp v with v|v
    · linarith only [v,m,yg,(cb yq k.le).2,(bound xq z.start.X).2]
    · linarith only [v,m,gy.2,(cb yq k.le).1,(bound xq z.start.X).1]
  · rcases le_abs.mp v with v|v
    · linarith only [v,m,z.start.X,(cb xg gb.2).1,(bound yg gy.2).1]
    · exact .inr (by linarith only [v])
  · rcases le_abs.mp v with v|v
    · linarith only [v,m,k,(cb yg gy.2).1,(bound xg gb.2).2]
    · linarith only [v,m,yq,(cb yg gy.2).2,(bound xg gb.2).1]

private theorem negative (z : Boost.Ends Q S e) (h : Window G S p)
    (l : -(67/1000)≤d) (u : d≤0) (k : Radial G Q d) :
    1+Q.a-G.a≤6/10*d := by
  have m : 0≤ -d := neg_nonneg.mpr u
  have s : -d≤67/1000 := by linarith only [l]
  have b := sin_ge_sub_cube m
  rw [sin_neg] at b
  have t : sin d ≤ 999/1000*d := by
    nlinarith only [b,u,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ m s 2) m]
  have sn : sin d ≤ 0 := by linarith only [t,u]
  have a : 1-cos d ≤ -(335/10000)*d := by
    nlinarith only [one_sub_sq_div_two_le_cos (x:=d),mul_le_mul_of_nonneg_right s m]
  have r := sub_nonneg.mpr (cos_le_one d)
  have hg : G.a≤153/100 := by linarith only [h.x.2]
  have hb : 38/100≤G.b := by linarith only [h.y.1]
  have hg' : 0≤G.a-1/2 := by linarith only [h.x.1]
  unfold Radial at k
  rw [abs_of_nonpos sn] at k
  rcases k with k|k
  · have x := mul_le_mul_of_nonneg_right z.start.X r
    have y := mul_le_mul_of_nonpos_right z.start.y sn
    have hq : Q.a≤53/100 := by linarith only [k,hg,x,y,a,t,u]
    have hy : 14/100≤Q.b := by
      rcases z.start.lower with v|⟨v,_⟩ <;> linarith only [v,hq]
    linarith only [k,x,a,t,u,mul_le_mul_of_nonpos_right hy sn]
  · have e := mul_nonpos_of_nonneg_of_nonpos hg' (sub_nonpos.mpr (cos_le_one d))
    linarith only [k,e,mul_le_mul_of_nonpos_right hb sn,t,u]

private theorem positive (z : Boost.Ends Q S e) (k : Q.b<45/100)
    (h : Window G S p) (l : 0≤d) (u : d≤25/100)
    (budget : d+e+rate*(G.a+S.a-2) ≤ 7/1000) (rad : Radial G Q d) :
    1+Q.a-G.a≤0 := by
  have m := sin_ge_sub_cube l
  have s : 989/1000*d ≤ sin d := by
    nlinarith only [m,l,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ l u 2) l]
  have sn : 0≤sin d := by linarith only [s,l]
  have hb : G.b≤40/100 := by linarith only [h.y.2]
  have hg' : 0≤G.a-1/2 := by linarith only [h.x.1]
  unfold Radial at rad
  rw [abs_of_nonneg sn] at rad
  rcases rad with v|v
  · have a : 1-cos d ≤ 125/1000*d := by
      nlinarith only [one_sub_sq_div_two_le_cos (x:=d),mul_le_mul_of_nonneg_right u l]
    have x := mul_le_mul_of_nonneg_right z.start.X (sub_nonneg.mpr (cos_le_one d))
    have y := mul_le_mul_of_nonneg_right k.le sn
    have r : 1+Q.a-G.a≤1/10*d := by linarith only [v,x,y,s,a,l]
    have d' : d≤9/1000 := by
      linarith only [z.free,budget,mul_le_mul_of_nonneg_left r rate_pos.le,
        mul_le_mul_of_nonneg_right rate_bounds.2 l]
    have a' : 1-cos d ≤ 45/10000*d := by
      nlinarith only [one_sub_sq_div_two_le_cos (x:=d),mul_le_mul_of_nonneg_right d' l]
    linarith only [v,x,y,s,a',l]
  · have e := mul_nonpos_of_nonneg_of_nonpos hg' (sub_nonpos.mpr (cos_le_one d))
    linarith only [v,e,mul_le_mul_of_nonneg_right hb sn,sn]

theorem displacement (z : Boost.Ends Q S e) (k : Q.b<45/100)
    (h : Window G S p) (t : d=Q.θ-G.θ) (b : p=e+d)
    (sep : ∀ x, G.inside x → ¬Q.inside x) :
    1+Q.a-G.a≤0 ∧ 1+Q.a-G.a≤6/10*d := by
  have l : -(67/1000) ≤ d := by linarith only [h.sum.1,b,fee_limit z]
  have u : d≤25/100 := by
    have g := mul_le_mul_of_nonneg_left
      (show Q.a+S.a-1 ≤ 138/1000 by linarith only [z.start.X,h.turn.v']) rate_pos.le
    linarith only [h.sum.2,b,z.free,g,rate_bounds.2]
  have r := radial z k h t sep l u
  rcases le_total d 0 with hd|hd
  · have n := negative z h l hd r
    exact ⟨by linarith only [n,hd],n⟩
  · have n := positive z k h hd u (by linarith only [h.budget,b]) r
    exact ⟨n,by linarith only [n,hd]⟩

end
end ElevenPilot.Short.Align
