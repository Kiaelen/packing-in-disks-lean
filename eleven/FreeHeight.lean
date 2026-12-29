module
public import LocalRigid

@[expose] public section
/-!
### A slider with no a priori height constraint

The midpoint of squares six and seven, and a point on square seven's
right edge opposite square eight, replace the full separation-axis test.
The bound is uniform up to 1/32 in each of the 31 active coordinates.
-/
namespace LocalEleven
open ElevenRoot SquareGrid Quadratic
noncomputable section
set_option maxHeartbeats 2400000

structure Within (ds : Moves) : Prop where
  valid : ∀ i, (ds i).Valid
  x : ∀ i, |(ds i).dx| ≤ 1/32
  y : ∀ i, |(ds i).dy| ≤ 1/32
  spin : ∀ i, |(ds i).s| ≤ 1/32
  height : (ds 6).dy = 0
  axis : (ds 6).s = 0

variable {t : Vec 26} {h r : ℝ} {ds : Moves}
theorem Within.slider (g : Within ds) (t : Vec 26) (h : ℝ) :
    moved t h ds 6 = ⟨1,0,t 12+(ds 6).dx,h⟩ := by
  have hq := (g.valid 6).1
  rw [g.axis] at hq
  have a : (ds 6).c = 1 := by nlinarith [(g.valid 6).2]
  change ((ds 6).act ⟨t 12,h,1,0⟩).pose = _
  simp [Motion.act,Tile.pose,g.axis,g.height,a]

theorem Within.vertical (g : Within ds) (he : Enclosed t) (hr : r ≤ 2.214)
    (hp : Packing (moved t h ds) 1 r) : -3/2 < h ∧ h < 3/2 := by
  have H := hp.2.2.1 6
  rw [g.slider] at H
  let x := t 12 + (ds 6).dx
  have corners (s : ℝ) (hs : |s| ≤ 1/2) := H (x-1/2,h+s) (by
    change closed ⟨1,0,x,h⟩ 1 _
    simp only [closed,X,Y,zero_mul,one_mul,add_zero,sub_zero]
    constructor
    · rw [sub_right_comm,sub_self,zero_sub,abs_neg]; norm_num
    · rwa [add_sub_cancel_left])
  have a := corners (-1/2) (by norm_num)
  have b := corners (1/2) (by norm_num)
  dsimp only at a b
  have hx : x ≤ -0.492 := by unfold x; linarith [range12 he,abs_le.mp (g.x 6)]
  have hx2 : 0.98 ≤ (x-1/2)^2 := by nlinarith only [hx]
  have hr' : r^2 < 4.91 := by nlinarith only [hr,hp.1]
  constructor <;> nlinarith only [a,b,hx2,hr']

lemma inside_tile {a b x y u v : ℝ} (h1 : |u*(x-a)+v*(y-b)| < 1/2)
    (h2 : |u*(y-b)-v*(x-a)| < 1/2) :
    inside (Tile.mk a b u v).pose 1 (x,y) := by
  simp only [inside,X,Y,Tile.pose,abs_lt]
  rw [abs_lt] at h1 h2
  constructor <;> constructor <;> linarith only [h1,h2]

lemma disk_inside {a b x y u v : ℝ} (hu : u^2+v^2=1)
    (h : (x-a)^2+(y-b)^2 < 1/4) :
    inside (Tile.mk a b u v).pose 1 (x,y) := by
  have e : (u*(x-a)+v*(y-b))^2 + (u*(y-b)-v*(x-a))^2 =
      (x-a)^2+(y-b)^2 := by
    linear_combination ((x-a)^2+(y-b)^2)*hu
  apply inside_tile
  · rw [abs_lt]
    constructor <;> nlinarith only [e,h,sq_nonneg (u*(y-b)-v*(x-a))]
  · rw [abs_lt]
    constructor <;> nlinarith only [e,h,sq_nonneg (u*(x-a)+v*(y-b))]

theorem Within.low (g : Within ds) (he : Enclosed t) (hr : r ≤ 2.214)
    (hp : Packing (moved t h ds) 1 r) : -1/2 ≤ h := by
  by_contra! ha
  have hb := (g.vertical he hr hp).1
  let x := t 12+(ds 6).dx
  let a := t 10+(ds 5).dx
  let b := t 11+(ds 5).dy
  have hx : -0.18 ≤ x-a ∧ x-a ≤ 0.18 := by
    unfold x a
    constructor <;> linarith only [range12 he,range10 he,abs_le.mp (g.x 6),abs_le.mp (g.x 5)]
  have hy : -0.93 ≤ h-b ∧ h-b ≤ 0.93 := by
    unfold b
    constructor <;> linarith only [ha,hb,range11 he,abs_le.mp (g.y 5)]
  have hd : (x-a)^2+(h-b)^2 < 1 := by nlinarith only [hx,hy]
  have hh := hp.2.2.2 6 5 (by decide)
  rw [g.slider] at hh
  apply hh ((x+a)/2,(h+b)/2)
  · change inside ⟨1,0,x,h⟩ 1 _
    simp only [inside,X,Y,one_mul,zero_mul,add_zero,sub_zero,abs_lt]
    constructor <;> constructor <;> linarith only [hx,hy]
  · change inside ((ds 5).act ⟨t 10,t 11,1,0⟩).pose 1 _
    simp only [Motion.act,mul_zero,mul_one,zero_add,sub_zero]
    apply disk_inside (g.valid 5).1
    change ((x+a)/2-a)^2+((h+b)/2-b)^2 < 1/4
    linarith only [hd]

lemma right_inside {a b x y u v : ℝ} (hu : u^2+v^2=1)
    (hs : -0.424 ≤ v ∧ v ≤ -0.364) (hp : 0 ≤ u)
    (hx : -0.315 ≤ x-a ∧ x-a ≤ -0.189)
    (hy : -0.398 ≤ y-b ∧ y-b ≤ 0.415) :
    inside (Tile.mk a b u v).pose 1 (x,y) := by
  have hu' : u ≤ 1 := by nlinarith only [hu,sq_nonneg v]
  have hu'' : u-0.46*v ≤ 1.102 := by
    nlinarith only [hu,sq_nonneg (0.46*u+v)]
  have hv : v ≤ 0 := by linarith only [hs]
  have h1 := mul_le_mul_of_nonneg_left hx.1 hp
  have h2 := mul_le_mul_of_nonneg_left hx.2 hp
  have h3 := mul_le_mul_of_nonpos_left hy.1 hv
  have h4 := mul_le_mul_of_nonpos_left hy.2 hv
  have h5 := mul_le_mul_of_nonneg_left hy.1 hp
  have h6 := mul_le_mul_of_nonneg_left hy.2 hp
  have h7 := mul_le_mul_of_nonpos_left hx.1 hv
  have h8 := mul_le_mul_of_nonpos_left hx.2 hv
  apply inside_tile
  · rw [abs_lt]; constructor <;> linarith only [hu',hs,hp,h1,h2,h3,h4]
  · rw [abs_lt]; constructor <;> linarith only [hu',hu'',hs,h5,h6,h7,h8]

theorem Within.high (g : Within ds) (he : Enclosed t) (hr : r ≤ 2.214)
    (hp : Packing (moved t h ds) 1 r) : h ≤ -1/4 := by
  by_contra! ha
  have hb := (g.vertical he hr hp).2
  let x := t 12+(ds 6).dx
  let y := min (h+1/2) 1
  have hy : 1/4 ≤ y ∧ y ≤ 1 := ⟨le_min (by linarith) (by norm_num),min_le_right _ _⟩
  have h7 : closed (moved t h ds 6) 1 (x+1/2,y) := by
    rw [g.slider]
    change closed ⟨1,0,x,h⟩ 1 _
    simp only [closed,X,Y,one_mul,zero_mul,add_zero,sub_zero,add_sub_cancel_left,abs_le]
    have h0 : h-1/2 ≤ y := le_min (by linarith) (by linarith)
    constructor <;> constructor <;> linarith [show y ≤ h+1/2 from min_le_left _ _]
  apply closed_avoid (hp.2.1 6) (hp.2.2.2 6 7 (by decide)) h7
  have h8 := hp.2.1 7
  change inside ((ds 7).act ⟨t 13,t 14,t 23,t 24⟩).pose 1 _
  have hc : 0.999 ≤ (ds 7).c ∧ (ds 7).c ≤ 1 := by
    constructor <;> nlinarith only [(g.valid 7).1,(g.valid 7).2,abs_le.mp (g.spin 7),sq_nonneg (ds 7).s]
  simp only [Motion.act]
  apply right_inside
  · exact h8
  · constructor <;> nlinarith only [range23 he,range24 he,hc,abs_le.mp (g.spin 7)]
  · nlinarith only [range23 he,range24 he,hc,abs_le.mp (g.spin 7)]
  · unfold x
    constructor <;> linarith only [range12 he,range13 he,abs_le.mp (g.x 6),abs_le.mp (g.x 7)]
  · constructor <;> linarith only [range14 he,hy,abs_le.mp (g.y 7)]

theorem Within.force (g : Within ds) (he : Enclosed t) (hr : r ≤ 2.214)
    (hp : Packing (moved t h ds) 1 r) : Height h :=
  ⟨g.low he hr hp,g.high he hr hp⟩

end
end LocalEleven
