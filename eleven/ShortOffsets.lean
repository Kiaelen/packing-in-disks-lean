module
public import ShortTurns

@[expose] public section

/-! ## Rotation and translation constraints at a short sector

E is the signed angle between the two internal axes after subtracting
the intended half turn. D is the signed angle from the outer anchor to
the first inner square. The sum E + D is independent of that first
square. Keeping this cancellation controls the position of its center.
-/
namespace ElevenPilot.Short.Align
open Real Twelve Pressure StarterPanel
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

variable {q t Q S G : Square} {b c : Bool} {d e p : ℝ}

def lead (g : Square) := 94/100*(g.b-397530/1000000)
def tail (t : Square) := 13409/10000*t.b-72433273/100000000

/-- Coarse bounds needed for the two separating-axis estimates. -/
structure Window (G S : Square) (p : ℝ) : Prop where
  x : 15/10 ≤ G.a ∧ G.a ≤ 153/100
  y : 38/100 ≤ G.b ∧ G.b ≤ 40/100
  turn : TurnNear S
  sum : -(15/1000) ≤ p ∧ p ≤ 1/100
  budget : p+rate*(G.a+S.a-2) ≤ 7/1000

theorem sep_faces (sep : ∀ z, q.inside z → ¬t.inside z) (b c : Bool) :
    ∀ z, (face q b).inside z → ¬(mirror (face (mirror t) c)).inside z := by
  intro z h f
  rw [mirror_inside,face_inside,mirror_inside] at f
  simp only [neg_neg,Prod.mk.eta] at f
  exact sep _ ((face_inside _ _ _).mp h) f

theorem demand (z : Boost.Ends Q S e) (y : Q.b<45/100) (f : TurnNear S)
    (angle : (mirror S).θ=Q.θ+π+e)
    (sep : ∀ p, Q.inside p → ¬(mirror S).inside p) :
    1-Q.a-S.a ≤ 5/100*e := by
  rcases le_total e 0 with he|he
  · have nonneg : 0≤Q.a+S.a-1 := by
      by_contra! k
      linarith only [z.free,he,mul_neg_of_pos_of_neg rate_pos k]
    linarith only [z.free,he,mul_le_mul_of_nonneg_right rate_bounds.2 nonneg,nonneg]
  have hu := fee_limit z
  have hc : 998/1000 ≤ cos e := by
    nlinarith only [one_sub_sq_div_two_le_cos (x:=e),pow_le_pow_left₀ he hu 2]
  have c : 0 ≤ cos e := by linarith only [hc]
  have a : 1-cos e≤26/1000*e := by
    nlinarith only [one_sub_sq_div_two_le_cos (x:=e),mul_le_mul_of_nonneg_right hu he,he]
  have r := sub_nonneg.mpr (cos_le_one e)
  have s := sin_nonneg_of_nonneg_of_le_pi he (by linarith only [hu,pi_gt_three])
  have hss := sin_le he
  have h₀ := tax_min e
  rw [abs_of_nonneg c,abs_of_nonneg s] at h₀
  have k := Three.sat sep
  dsimp only at k
  rw [show (mirror S).θ-Q.θ=e+π by linarith only [angle],
    cos_add_pi,sin_add_pi,abs_neg,abs_neg,abs_of_nonneg c,abs_of_nonneg s] at k
  have x : 510/1000≤Q.a := by linarith only [z.short.1,f.v']
  have qx : 0 ≤ Q.a := by linarith only [x]
  have qy : 0 ≤ Q.b := by linarith only [z.start.y]
  have tx : 0 ≤ S.a := by linarith only [f.v]
  have ty : 0 ≤ S.b := by linarith only [f.w]
  have sy := mul_le_mul_of_nonneg_right f.w' s
  have qy' := mul_le_mul_of_nonneg_right y.le s
  change (1+cos e+sin e)/2 ≤ |(-cos e)*S.a-(-sin e)*(-S.b)-Q.a| ∨
    (1+cos e+sin e)/2 ≤ |(-sin e)*S.a+(-cos e)*(-S.b)-Q.b| ∨
    (1+cos e+sin e)/2 ≤ |S.a-(-cos e)*Q.a-(-sin e)*Q.b| ∨
    (1+cos e+sin e)/2 ≤ |-S.b+(-sin e)*Q.a-(-cos e)*Q.b| at k
  rcases k with k|k|k|k
  · rcases le_abs.mp k with k|k
    · linarith only [k,h₀,qx,mul_nonneg c tx,mul_nonneg s ty]
    · linarith only [k,sy,a,hss,he,mul_le_mul_of_nonneg_right f.v r]
  · rcases le_abs.mp k with k|k
    · linarith only [k,h₀,qy,mul_nonneg s tx,mul_le_mul_of_nonneg_left f.w' c,cos_le_one e]
    · linarith only [k,h₀,y,mul_nonneg c ty,mul_le_mul_of_nonneg_left f.v' s,hss,hu]
  · rcases le_abs.mp k with k|k
    · linarith only [k,qy',s,he,mul_le_mul_of_nonneg_right x r,r]
    · linarith only [k,h₀,tx,mul_nonneg c qx,mul_nonneg s qy]
  · rcases le_abs.mp k with k|k
    · linarith only [k,h₀,ty,mul_nonneg s qx,mul_le_mul_of_nonneg_left y.le c,cos_le_one e]
    · linarith only [k,h₀,f.w',mul_nonneg c qy,mul_le_mul_of_nonneg_left z.start.X s,hss,hu]

end
end ElevenPilot.Short.Align
