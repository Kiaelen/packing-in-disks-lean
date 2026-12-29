module
public import QPack
public import QRoot
@[expose] public section

/-! ## The complete interval of motion at the algebraic configuration
At the top a point on the seventh right edge would enter tile eight.
At the bottom the sixth and seventh interiors would overlap. -/
namespace ElevenRoot
open Quadratic SquareGrid Filter Topology
noncomputable section
set_option maxHeartbeats 2400000

def layout (t : Vec 26) (h : ℝ) : Fin 11 → Pose := fun i => (board t h i).pose

private lemma avoids {a b : ℝ} {q : Pose} (H : apart ⟨1,0,a,b⟩ q 1)
    {x y : ℝ} (hx : |x-a| ≤ 1/2) (hy : |y-b| ≤ 1/2) (hc : inside q 1 (x,y)) : False := by
  let z (t : ℝ) := (a+(1-t)*(x-a),b+(1-t)*(y-b))
  have hz : z 0 = (x,y) := by simp [z]
  have hi : ∀ᶠ t in 𝓝 (0:ℝ), |X q (z t)-q.a| < 1/2 := by
    apply ContinuousAt.eventually_lt (f := fun t => |X q (z t)-q.a|)
      (g := fun _ => 1/2) _ continuousAt_const
    · rw [hz]; exact hc.1
    · simp only [X,z]; fun_prop
  have hj : ∀ᶠ t in 𝓝 (0:ℝ), |Y q (z t)-q.b| < 1/2 := by
    apply ContinuousAt.eventually_lt (f := fun t => |Y q (z t)-q.b|)
      (g := fun _ => 1/2) _ continuousAt_const
    · rw [hz]; exact hc.2
    · simp only [Y,z]; fun_prop
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,ht',hp⟩ := (hpos.and (((eventually_lt_nhds zero_lt_one).and
    (hi.and hj)).filter_mono nhdsWithin_le_nhds)).exists
  apply H (z t) _ hp
  simp only [inside,X,Y,z,zero_mul,one_mul,add_zero,sub_zero]
  exact ⟨Twelve.Rigid.shrink_coordinate x a t hx ht ht',
    Twelve.Rigid.shrink_coordinate y b t hy ht ht'⟩

variable {t : Vec 26} {h : ℝ}

theorem slider_axis (t : Vec 26) (h : ℝ) : layout t h 6 = ⟨1,0,t 12,h⟩ := by
  change (Tile.mk (t 12) h 1 0).pose = _
  simp [Tile.pose]

theorem height_bound (he : Enclosed t) (hp : Packing (layout t h) 1 (t 25)) :
    -3/2 < h ∧ h < 3/2 := by
  have H := hp.2.2.1 6
  rw [slider_axis] at H
  have corners (s : ℝ) (hs : |s| ≤ 1/2) := H (t 12-1/2,h+s) (by
    simp only [closed,X,Y,zero_mul,one_mul,add_zero,sub_zero]
    constructor
    · rw [sub_right_comm,sub_self,zero_sub,abs_neg]; norm_num
    · rwa [add_sub_cancel_left])
  have a := corners (-1/2) (by norm_num)
  have b := corners (1/2) (by norm_num)
  dsimp only at a b
  have hx : 1 ≤ (t 12-1/2)^2 := by nlinarith [range12 he]
  have hr : (t 25)^2 < 5 := by nlinarith [radius_bounds he,hp.1]
  constructor <;> nlinarith

private theorem floor_bound (he : Enclosed t) (hp : Packing (layout t h) 1 (t 25)) :
    bottom t ≤ h := by
  by_contra! hn
  unfold bottom at hn
  have H := hp.2.2.2 6 5 (by decide)
  rw [slider_axis] at H
  change apart _ (Tile.mk (t 10) (t 11) 1 0).pose 1 at H
  apply H (t 12,(t 11+h)/2)
  · simp only [inside,X,Y,one_mul,zero_mul,add_zero,sub_zero,abs_lt]
    constructor <;> constructor <;> linarith [height_bound he hp,range11 he]
  · simp only [inside,X,Y,Tile.pose,one_mul,zero_mul,add_zero,sub_zero,abs_lt]
    constructor <;> constructor <;> linarith [height_bound he hp,range10 he,range11 he,range12 he]

private theorem right_edge (he : Enclosed t) {y : ℝ}
    (hu : top t + 1/2 < y) (hy : y ≤ 1) :
    inside (layout t h 7) 1 (t 12+1/2,y) := by
  have hp : 0 < t 23 := by linarith [range23 he]
  have hm : 0 ≤ y := by linarith [top_range he]
  have h1 : -0.26 ≤ t 12+1/2-t 13 ∧ t 12+1/2-t 13 ≤ -0.25 := by
    constructor <;> linarith [range12 he,range13 he]
  have h2 : -0.62 ≤ y-t 14 ∧ y-t 14 ≤ 0.39 := by constructor <;> linarith [range14 he]
  have a : -0.25 ≤ t 23*(t 12+1/2-t 13) ∧ t 23*(t 12+1/2-t 13) ≤ -0.20 := by
    constructor <;> nlinarith [range23 he]
  have b : -0.16 ≤ t 24*(y-t 14) ∧ t 24*(y-t 14) ≤ 0.25 := by
    constructor <;> nlinarith [range24 he]
  have c : -0.1 ≤ t 24*(t 12+1/2-t 13) := by nlinarith [range24 he]
  have d : t 23*(y-t 14) < 0.4 := by nlinarith [range23 he]
  unfold top at hu
  rw [← lt_sub_iff_add_lt,← lt_sub_iff_add_lt',div_lt_iff₀ hp] at hu
  change inside (Tile.mk (t 13) (t 14) (t 23) (t 24)).pose 1 _
  simp only [inside,Tile.pose,X,Y,abs_lt]
  constructor <;> constructor <;> linarith only [a,b,c,d,hu]

theorem slider_iff (he : Enclosed t) (hc : Contacts t) :
    Packing (layout t h) 1 (t 25) ↔ Moving t h := by
  refine ⟨fun hp => ⟨floor_bound he hp,?_⟩,family he hc⟩
  by_contra! hn
  have H := hp.2.2.2 6 7 (by decide)
  rw [slider_axis] at H
  let y := min (h+1/2) 1
  have he' : top t + 1/2 < y := lt_min (by linarith) (by linarith [top_range he])
  apply avoids H (x:=t 12+1/2) (y:=y) _ _ (right_edge he he' (min_le_right _ _))
  · rw [add_sub_cancel_left]; norm_num
  · rw [abs_le]
    have aux : h-1/2 ≤ y := le_min (by linarith) (by linarith [height_bound he hp])
    constructor <;> linarith [show y ≤ h+1/2 from min_le_left _ _]

theorem slider_family :
    ∃ t : Vec 26, Contacts t ∧ Enclosed t ∧
      2.213866846133286448840042886874505350034675067281832371153615 < t 25 ∧
      t 25 < 2.213866846133286448840042886874505350034675067281832371153616 ∧
      bottom t < top t ∧
      ∀ h, Packing (layout t h) 1 (t 25) ↔ bottom t ≤ h ∧ h ≤ top t := by
  obtain ⟨t,⟨he,hc⟩,_⟩ := contacts_unique
  exact ⟨t,hc,he,(radius_bounds he).1,(radius_bounds he).2,moving_nontrivial he,
    fun _ => slider_iff he hc⟩

end
end ElevenRoot
