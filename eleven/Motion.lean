module
public import QGeo
@[expose] public section

/-!
# Perturbations of a square

A perturbation gives a translation in fixed world coordinates and a
relative unit direction (c,s). In the small neighborhood the sine s
is a valid local parameter, and 0 ≤ 1-c ≤ s². No differentiability of
the active separation axis is assumed.
-/
namespace LocalEleven
open ElevenRoot SquareGrid Filter Topology
noncomputable section
set_option maxHeartbeats 1600000

structure Motion where
  dx : ℝ
  dy : ℝ
  c : ℝ
  s : ℝ

def Motion.Valid (d : Motion) : Prop := d.c^2+d.s^2 = 1 ∧ 0 ≤ d.c

structure Motion.Small (d : Motion) (m : ℝ) : Prop where
  valid : d.Valid
  x : |d.dx| ≤ m
  y : |d.dy| ≤ m
  spin : |d.s| ≤ m
  limit : m ≤ 1/10000

def Motion.act (d : Motion) (p : Tile) : Tile :=
  ⟨p.x+d.dx,p.y+d.dy,d.c*p.u-d.s*p.v,d.c*p.v+d.s*p.u⟩

def Motion.RX (d : Motion) (x y : ℝ) : ℝ := d.c*x-d.s*y
def Motion.RY (d : Motion) (x y : ℝ) : ℝ := d.c*y+d.s*x

def idle : Motion := ⟨0,0,1,0⟩

variable {m : ℝ} {d e : Motion} {p q : Tile}

theorem Motion.Valid.act (h : d.Valid) (hp : p.Unit) : (d.act p).Unit := by
  unfold Tile.Unit Motion.act
  dsimp only
  unfold Tile.Unit at hp
  linear_combination (p.u^2+p.v^2)*h.1 + hp

lemma Motion.Small.nonneg (h : d.Small m) : 0 ≤ m := (abs_nonneg _).trans h.spin
lemma Motion.Small.co (h : d.Small m) : |d.c - 1| ≤ m^2 := by
  have e := h.valid.1
  have up : d.c ≤ 1 := by nlinarith [sq_nonneg d.s]
  rw [abs_of_nonpos (sub_nonpos.mpr up)]
  have ss := pow_le_pow_left₀ (abs_nonneg d.s) h.spin 2
  rw [sq_abs] at ss
  nlinarith [mul_nonneg h.valid.2 (sub_nonneg.mpr up)]

lemma Motion.Small.rx (h : d.Small m) {x y r : ℝ} (hx : |x| ≤ r) (hy : |y| ≤ r) :
    |d.RX x y-x| ≤ (m^2+m)*r := by
  rw [RX,show d.c*x-d.s*y-x = (d.c-1)*x-d.s*y by ring,add_mul]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul h.co hx (abs_nonneg _) (sq_nonneg _))
    (mul_le_mul h.spin hy (abs_nonneg _) h.nonneg)

lemma Motion.Small.ry (h : d.Small m) {x y r : ℝ} (hx : |x| ≤ r) (hy : |y| ≤ r) :
    |d.RY x y-y| ≤ (m^2+m)*r := by
  rw [RY,show d.c*y+d.s*x-y = (d.c-1)*y+d.s*x by ring,add_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul h.co hy (abs_nonneg _) (sq_nonneg _))
    (mul_le_mul h.spin hx (abs_nonneg _) h.nonneg)

lemma Motion.Small.zero (h : d.Small 0) : d = idle := by
  have dx := abs_nonpos_iff.mp h.x
  have dy := abs_nonpos_iff.mp h.y
  have ds := abs_nonpos_iff.mp h.spin
  have dc : d.c = 1 := by
    have g := h.co
    norm_num at g
    exact sub_eq_zero.mp g
  cases d
  simp_all only [idle]

lemma Motion.axis (d : Motion) (p : Tile) (k f : Bool) :
    (d.act p).normalX k f = d.RX (p.normalX k f) (p.normalY k f) ∧
    (d.act p).normalY k f = d.RY (p.normalX k f) (p.normalY k f) := by
  cases k <;> simp [Motion.act,Tile.normalX,Tile.normalY,RX,RY] <;> constructor <;> ring

lemma axes_unit (hp : p.Unit) (k f : Bool) :
    (p.normalX k f)^2+(p.normalY k f)^2 = 1 := by
  unfold Tile.Unit at hp
  cases k <;> cases f <;> norm_num [sn,Tile.normalX,Tile.normalY] <;> linarith

lemma unit_coords {x y : ℝ} (h : x^2+y^2=1) : |x| ≤ 1 ∧ |y| ≤ 1 := by
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith [sq_nonneg x,sq_nonneg y]

theorem closed_avoid {p q : Pose} (hp : valid p) (hd : apart p q 1)
    {z : Point} (hc : closed p 1 z) : ¬ inside q 1 z := by
  intro h
  let w (t : ℝ) := world p (p.a+(1-t)*(X p z-p.a)) (p.b+(1-t)*(Y p z-p.b))
  have hz : w 0 = z := by simpa only [w,sub_zero,one_mul,add_sub_cancel] using world_frame hp z
  have hi : ∀ᶠ t in 𝓝 (0:ℝ), |X q (w t)-q.a| < 1/2 := by
    apply ContinuousAt.eventually_lt (f := fun t => |X q (w t)-q.a|)
      (g := fun _ => 1/2) _ continuousAt_const
    · rw [hz]; exact h.1
    · simp only [X,w,world]; fun_prop
  have hj : ∀ᶠ t in 𝓝 (0:ℝ), |Y q (w t)-q.b| < 1/2 := by
    apply ContinuousAt.eventually_lt (f := fun t => |Y q (w t)-q.b|)
      (g := fun _ => 1/2) _ continuousAt_const
    · rw [hz]; exact h.2
    · simp only [Y,w,world]; fun_prop
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,ht',hp'⟩ := (hpos.and (((eventually_lt_nhds zero_lt_one).and
    (hi.and hj)).filter_mono nhdsWithin_le_nhds)).exists
  apply hd (w t) _ hp'
  unfold w inside
  rw [(frame_world hp _ _).1,(frame_world hp _ _).2]
  exact ⟨Twelve.Rigid.shrink_coordinate _ _ _ hc.1 ht ht',
    Twelve.Rigid.shrink_coordinate _ _ _ hc.2 ht ht'⟩

end
end LocalEleven
