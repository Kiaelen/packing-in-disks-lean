module
public import ShortSlope

@[expose] public section

/-! ## Converting slack to coordinates in the common frame -/
namespace ElevenPilot.Short
open Twelve Real
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def Close (t : Vertex) (q : Square) (a : ℝ) : Prop :=
  |q.θ-a-π/2|≤31/1000 ∧
  |sin (q.θ-a-π/2)|≤31/1000 ∧
  |q.a*cos (q.θ-a)-q.b*sin (q.θ-a)+t.Y|≤121/4000 ∧
  |q.b*cos (q.θ-a)+q.a*sin (q.θ-a)-t.X|≤121/4000

private theorem sine {u : ℝ} (h : |u|≤123/4000) :
    |sin u-u| ≤ 5/1000000 := by
  have a (v : ℝ) (l : 0≤v) (k : v≤123/4000) : |sin v-v|≤5/1000000 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (sin_le l))]
    linarith only [sin_ge_sub_cube l,pow_le_pow_left₀ l k 3]
  rcases le_total 0 u with hl|hl
  · exact a u hl (abs_le.mp h).2
  · have m := a (-u) (by linarith) (by linarith [(abs_le.mp h).1])
    rwa [sin_neg,show -sin u- -u=-(sin u-u) by ring,abs_neg] at m

private theorem cosine {u : ℝ} (h : |u|≤123/4000) :
    |cos u-1| ≤ 1/2000 := by
  rw [abs_of_nonpos (sub_nonpos.mpr (cos_le_one u))]
  have k := pow_le_pow_left₀ (abs_nonneg u) h 2
  rw [sq_abs] at k
  linarith only [k,one_sub_sq_div_two_le_cos (x:=u)]

private theorem product {x y a b : ℝ} (h : |x|≤a) (g : |y|≤b) :
    |x*y|≤a*b := by
  rw [abs_mul]
  exact mul_le_mul h g (abs_nonneg _) ((abs_nonneg _).trans h)

theorem Level.nonneg {x y : ℝ} {near : Bool} {X Y L H : ℝ}
    (g : Level x y near X Y L H) : 0≤L-H := by
  unfold Level at g
  split at g
  · exact g.1
  · linarith only [g]

private theorem first_coordinate {x y X Y u v : ℝ}
    (hu : |u|≤123/4000) (hv : |u-v|≤13/4000)
    (hx : |X|≤1615/1000) (hy : |Y|≤1615/1000)
    (ho : |y|≤1541/1000) (hd : |Y-y|≤147/2000)
    (f : |X-x-y*v|≤177/8000) :
    |X*cos u-Y*sin u-x|≤121/4000 := by
  have h₁ := product hx (cosine hu)
  have h₂ := product hy (sine hu)
  have h₃ := product ho hv
  have h₄ := product hd hu
  rw [abs_le] at h₁ h₂ h₃ h₄ f ⊢
  constructor <;> linarith only [h₁,h₂,h₃,h₄,f]

theorem Level.close {t : Vertex} {q : Square} {a L H : ℝ} {near : Bool}
    (g : Level t.X t.Y near q.a q.b L H)
    (hx : |t.X|≤1541/1000) (hy : |t.Y|≤1541/1000)
    (small : L-H≤7/4000)
    (lo : L-13/4000 ≤ q.θ-a-π/2) (hi : q.θ-a-π/2 ≤ H+13/4000) :
    Close t q a := by
  unfold Level at g
  split at g
  · obtain ⟨d,e,f,k,p,s⟩ := g
    let u := q.θ-a-π/2
    let v := (L+H)/2
    have hu : |u|≤123/4000 := by
      unfold u
      rw [abs_le] at e ⊢
      constructor <;> linarith only [d,e,small,lo,hi]
    have hv : |u-v|≤13/4000 := by
      unfold u v
      rw [abs_le]
      constructor <;> linarith only [d,lo,hi]
    have hl : |q.a-t.X|≤147/2000 := by linarith only [small,f]
    have hr : |q.b-t.Y|≤147/2000 := by linarith only [small,k]
    have ax : |q.a|≤1615/1000 := by
      rw [abs_le] at hl hx ⊢
      constructor <;> linarith only [hl,hx]
    have ay : |q.b|≤1615/1000 := by
      rw [abs_le] at hr hy ⊢
      constructor <;> linarith only [hr,hy]
    have gp : |q.a-t.X-t.Y*v|≤177/8000 := by unfold v;linarith only [small,p]
    have gs : |q.b-t.Y-(-t.X)*v|≤177/8000 := by rw [neg_mul,sub_neg_eq_add];unfold v;linarith only [small,s]
    have x := first_coordinate hu hv ax ay hy hr gp
    have y := first_coordinate hu hv ay (by rwa [abs_neg] : |-q.a| ≤ 1615/1000)
      (by rwa [abs_neg] : |-t.X| ≤ 1541/1000) (by rwa [neg_sub_neg,abs_sub_comm]) gs
    refine ⟨hu.trans (by norm_num),?_,?_,?_⟩
    · rw [show q.θ-a-π/2=u by rfl]
      have h := sine hu
      rw [abs_le] at h hu ⊢
      constructor <;> linarith only [h,hu]
    · rw [show q.θ-a=u+π/2 by unfold u;ring,cos_add_pi_div_two,sin_add_pi_div_two]
      rw [abs_le] at y ⊢
      constructor <;> linarith only [y]
    · rw [show q.θ-a=u+π/2 by unfold u;ring,cos_add_pi_div_two,sin_add_pi_div_two]
      rw [abs_le] at x ⊢
      constructor <;> linarith only [x]
  · linarith only [g,small]

end
end ElevenPilot.Short
