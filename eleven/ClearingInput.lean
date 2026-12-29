module
public import ClearingAffine
public import RimSharper
@[expose] public section

/-! ## Initial support inequalities and domain for the eight-site linear programs -/
namespace ElevenPilot.Clearing
open Real Twelve Pressure Pressure.Rim Short
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

def radiusFloor : Index → ℤ :=
  ![0,1510000,1450000,1000000,1450000,1000000,1510000,0]

def facets : Index → List Ray :=
  ![[⟨-1,1,-675000⟩,⟨1,-1,1100000⟩],[],[⟨-1,-1,-1900000⟩],[],[⟨-1,1,-2020000⟩],[],
    [⟨-1,-1,-1700000⟩,⟨-2,-1,-3380000⟩],
    [⟨-1,1,0⟩,⟨-1,-1,0⟩,⟨1,1,1100000⟩,⟨1,-1,1100000⟩]]

def foundation : Domain :=
  ![⟨330000,-658000,-1989676,658000,-90000,-1413716⟩,
    ⟨1400000,-630000,-2024582,1657000,30000,-1553343⟩,
    ⟨620000,350000,-2373648,1657000,1410000,-1535889⟩,
    ⟨880000,-460000,-820305,1657000,370000,-139626⟩,
    ⟨640000,-1400000,767944,1340000,-720000,1308997⟩,
    ⟨880000,-700000,767944,1657000,280000,1553344⟩,
    ⟨1300000,120000,1099557,1630000,770000,1658063⟩,
    ⟨342000,-550000,-1466077,657010,550000,1099558⟩]

variable {F : Sites}

private theorem envelope {p : Square} (h : p.far ≤ StarterPanel.R^2) :
    |p.a| ≤ 1657/1000 ∧ |p.b| ≤ 1657/1000 := by
  norm_num [Square.far,StarterPanel.R] at h
  constructor
  · nlinarith only [h,abs_nonneg p.b,sq_nonneg (|p.b|)]
  · nlinarith only [h,abs_nonneg p.a,sq_nonneg (|p.a|)]

theorem Outside.size (h : Outside F) (i : Index) : Short.wide (F i) := by
  obtain ⟨ha,hb⟩ := envelope (h.wall i)
  norm_num [Short.wide,localX,localY,abs_mul]
  constructor <;> linarith only [ha,hb]

theorem Outside.location (h : Outside F) : Located foundation F := by
  have bound (i : Index) : (F i).a ≤ 1657/1000 :=
    (le_abs_self _).trans (envelope (h.wall i)).1
  intro i
  fin_cases i
  · have hx : (F 0).a ≤ 658/1000 := h.t.X
    have hy : 9/100 ≤ -(F 0).b := h.t.y
    have hY : -(F 0).b ≤ 658/1000 := h.t.Y
    have a := mul_le_mul_of_nonneg_right rate_bounds.1
      (by linarith only [h.tx] : 0 ≤ (F 0).a+1/2)
    have b := mul_le_mul_of_nonneg_right rate_bounds.2
      (by linarith only [h.tx] : 0 ≤ (F 0).a+1/2)
    constructor <;> norm_num [foundation,localX,localY,rot,origin] <;>
      linarith only [h.tx,hx,hy,hY,a,b]
  · have l := h.first.low
    have u := h.first.high
    norm_num [tick,turnUnit] at l u
    constructor <;> norm_num [foundation,localX,localY,rot] <;>
      linarith only [h.first.x,h.first.y,h.first.Y,bound 1,l,u,pi_gt_d20,pi_lt_d20]
  · obtain ⟨hx,hy,hY,l,u,-,-⟩ := h.three
    norm_num [Track.fence,tick,turnUnit] at hx hy hY l u
    constructor <;> norm_num [foundation,localX,localY,rot] <;>
      linarith only [hx,hy,hY,bound 2,l,u,pi_gt_d20,pi_lt_d20]
  · obtain ⟨hx,hy,hY,l,u,-,-⟩ := h.four
    norm_num [Track.fence,tick,turnUnit] at hx hy hY l u
    constructor <;> norm_num [foundation,localX,localY,rot] <;>
      linarith only [hx,hy,hY,bound 3,l,u,pi_gt_d20,pi_lt_d20]
  · have l := h.fifth.low
    have u := h.fifth.high
    norm_num [tick,turnUnit] at l u
    constructor <;> norm_num [foundation,localX,localY,rot] <;>
      linarith only [h.fifth.x,h.fifth.X,h.fifth.y,h.fifth.Y,l,u,pi_gt_d20,pi_lt_d20]
  · obtain ⟨hx,hy,hY,l,u,-,-⟩ := h.six
    norm_num [Track.fence,tick,turnUnit] at hx hy hY l u
    constructor <;> norm_num [foundation,localX,localY,rot] <;>
      linarith only [hx,hy,hY,bound 5,l,u,pi_gt_d20,pi_lt_d20]
  · have l := h.seven.low
    have u := h.seven.high
    norm_num [tick,turnUnit] at l u
    constructor <;> norm_num [foundation,localX,localY,rot] <;>
      linarith only [h.seven.x,h.seven.X,h.seven.y,h.seven.Y,l,u,pi_gt_d20,pi_lt_d20]
  · obtain ⟨l,u⟩ := h.angleU
    norm_num [tick,turnUnit] at l u
    obtain ⟨hy,hY⟩ := abs_lt.mp h.u.height
    constructor <;> norm_num [foundation,localX,localY,rot] <;>
      linarith only [h.u.low,h.u.high,hy,hY,l,u,pi_gt_d20,pi_lt_d20]

private theorem rays (h : Outside F) (i : Index) :
    ∀ r ∈ facets i, r.holds (localX (F i)) (localY (F i)) := by
  fin_cases i <;> norm_num [facets,Ray.holds,localX,localY]
  · have hx : (F 0).a + -(F 0).b ≤ 11/10 := h.t.upper
    have hy : 7/10 ≤ (F 0).a + -(F 0).b ∨
        27/40 ≤ (F 0).a + -(F 0).b ∧ 3/10 ≤ (F 0).a := h.t.lower
    rcases hy with hy|⟨hy,-⟩ <;> constructor <;> linarith only [hx,hy]
  · have hb := h.three.y
    norm_num [Track.fence] at hb
    have hp := h.thick.span
    rw [abs_of_nonneg (by linarith only [hb] : 0 ≤ (F 2).b)] at hp
    linarith only [hp]
  · linarith only [h.fifth.total]
  · constructor <;> linarith only [h.seven.sum,h.seven.cap]
  · have lo := le_abs_self (F 7).b
    have hi := neg_le_abs (F 7).b
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [lo,hi,h.u.folded,h.u.roof]

private theorem radial (h : Outside F) (i : Index) :
    ((radiusFloor i : ℝ))^2 ≤ (localX (F i))^2+(localY (F i))^2 := by
  fin_cases i <;> norm_num [radiusFloor,localX,localY]
  · positivity
  · linarith only [h.first.radial]
  · linarith only [h.thick.radial]
  · linarith only [h.outer 3 (by decide) (by decide)]
  · linarith only [h.fifth.radius]
  · linarith only [h.outer 5 (by decide) (by decide)]
  · linarith only [h.seven.radial]
  · positivity

theorem Outside.ground (h : Outside F) (i : Index) :
    Ground (radiusFloor i) (facets i) (F i) := by
  refine ⟨?_,?_,radial h i,rays h i⟩
  · refine lt_of_lt_of_le ?_ (h.location i).x
    fin_cases i <;> norm_num [foundation]
  have hw := h.wall i
  norm_num [StarterPanel.R,Square.far] at hw
  norm_num [localX,localY,abs_mul]
  linarith only [hw]

end
end ElevenPilot.Clearing
