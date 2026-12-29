module
public import SquareGrid
public import QSpec

@[expose] public section

/-! ## Center coordinates with unit vectors as frames
The four signed corners suffice for containment and the four signed
projections onto any one oriented normal suffice for separation. -/
namespace ElevenRoot
open SquareGrid Quadratic
noncomputable section
set_option maxHeartbeats 1600000

structure Tile where
  x : ℝ
  y : ℝ
  u : ℝ
  v : ℝ

def Tile.pose (p : Tile) : Pose :=
  ⟨p.u,p.v,p.u*p.x+p.v*p.y,p.u*p.y-p.v*p.x⟩

def Tile.Unit (p : Tile) := p.u^2+p.v^2 = 1

def sn (s : Bool) : ℝ := if s then 1 else -1

def Tile.normalX (p : Tile) (k s : Bool) : ℝ :=
  sn s * (if k then -p.v else p.u)
def Tile.normalY (p : Tile) (k s : Bool) : ℝ :=
  sn s * (if k then p.u else p.v)

def Tile.cx (p : Tile) (s t : Bool) : ℝ := 2*p.x+sn s*p.u-sn t*p.v
def Tile.cy (p : Tile) (s t : Bool) : ℝ := 2*p.y+sn s*p.v+sn t*p.u

def Wall (p : Tile) (r : ℝ) (s t : Bool) : Prop :=
  p.cx s t ^ 2 + p.cy s t ^ 2 ≤ (2*r)^2

def Face (p q : Tile) (k d s t : Bool) : Prop :=
  1 ≤ p.normalX k d * (q.cx s t - 2*p.x) + p.normalY k d * (q.cy s t - 2*p.y)

private lemma pick_plus (z : ℝ) : ∃ s : Bool, sn s*z = |z| := by
  rcases le_total 0 z with h|h
  · exact ⟨true,by simp [sn,abs_of_nonneg h]⟩
  · exact ⟨false,by simp [sn,abs_of_nonpos h]⟩

theorem from_walls {p : Tile} {r : ℝ} (hp : p.Unit) (hw : ∀ s t, Wall p r s t) :
    ∀ z, closed p.pose 1 z → z.1^2+z.2^2 ≤ r^2 := by
  apply contains_all (p:=p.pose) (s:=1) (r:=r) hp
  obtain ⟨s,hs⟩ := pick_plus p.pose.a
  obtain ⟨t,ht⟩ := pick_plus p.pose.b
  have e : ((|p.pose.a|+1/2)^2+(|p.pose.b|+1/2)^2)*4 =
      p.cx s t ^ 2 + p.cy s t ^ 2 := by
    rw [← hs,← ht]
    unfold Tile.cx Tile.cy Tile.pose
    dsimp only
    unfold Tile.Unit at hp
    cases s <;> cases t <;> simp only [sn,Bool.false_eq_true,ite_false,ite_true] <;>
      linear_combination (4*(p.x^2+p.y^2)-2)*hp
  have h := hw s t
  unfold Wall at h
  linarith only [h,e]

private theorem low_project (w d : ℝ) (hd : |d| < 1/2) :
    -|w| ≤ 2*w*d := by
  have a : |w*d| ≤ |w| * (1/2) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hd.le (abs_nonneg _)
  linarith [neg_le_abs (w*d)]

private theorem pick_minus (z : ℝ) : ∃ s : Bool, sn s*z = -|z| := by
  obtain ⟨s,h⟩ := pick_plus (-z)
  rw [abs_neg,mul_neg] at h
  exact ⟨s,by linarith⟩

theorem min_projection (q : Tile) (hq : q.Unit) (z : Point) (hz : inside q.pose 1 z)
    (u v : ℝ) :
    ∃ s t, u*q.cx s t + v*q.cy s t ≤ 2*(u*z.1+v*z.2) := by
  let a := u*q.u+v*q.v
  let b := v*q.u-u*q.v
  obtain ⟨s,hs⟩ := pick_minus a
  obtain ⟨t,ht⟩ := pick_minus b
  have ha := low_project a _ hz.1
  have hb := low_project b _ hz.2
  have e : u*q.cx s t + v*q.cy s t =
      2*(u*q.x+v*q.y)+sn s*a+sn t*b := by unfold Tile.cx Tile.cy a b; ring
  have f : 2*(u*z.1+v*z.2) = 2*(u*q.x+v*q.y) +
      2*a*(X q.pose z-q.pose.a) + 2*b*(Y q.pose z-q.pose.b) := by
    unfold X Y Tile.pose a b
    dsimp only
    unfold Tile.Unit at hq
    linear_combination (2*(u*(q.x-z.1)+v*(q.y-z.2)))*hq
  refine ⟨s,t,?_⟩
  rw [e,hs,ht,f]
  exact add_le_add (add_le_add le_rfl ha) hb

theorem max_projection (p : Tile) (z : Point) (hz : inside p.pose 1 z) (k d : Bool) :
    2*(p.normalX k d * z.1 + p.normalY k d*z.2) <
      1 + 2*(p.normalX k d*p.x + p.normalY k d*p.y) := by
  obtain ⟨ha,hb⟩ := hz
  simp only [X,Y,Tile.pose,abs_lt] at ha hb
  cases k <;> cases d <;> norm_num [Tile.normalX,Tile.normalY,sn] <;> linarith

theorem from_face {p q : Tile} (hq : q.Unit) (k d : Bool)
    (he : ∀ s t, Face p q k d s t) : apart p.pose q.pose 1 := by
  intro z hp hq'
  obtain ⟨s,t,h⟩ := min_projection q hq z hq' (p.normalX k d) (p.normalY k d)
  have a := he s t
  unfold Face at a
  linarith only [a,h,max_projection p z hp k d]

theorem swap_apart {p q : Pose} (h : apart p q 1) : apart q p 1 :=
  fun z hq hp => h z hp hq

end
end ElevenRoot
