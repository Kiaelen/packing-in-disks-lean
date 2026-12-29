module
public import LocalEleven
@[expose] public section

/-! ## Stability of the slider in the fixed angular frame

Use two points of the closed seventh square. They cannot lie strictly
inside either neighbour. In each neighbour's original frame their
transverse coordinate is at most 1/8 in absolute value, even after
translation. Consequently the sine term in the normal projection costs
at most m/8. The cosine factor can only decrease its absolute value.
-/
namespace LocalEleven
open ElevenRoot SquareGrid Quadratic
noncomputable section
set_option maxHeartbeats 2200000

variable {t : Vec 26} {h r m : ℝ} {ds : Moves}

private theorem slider_inside {x y a b u v : ℝ} {d : Motion} (hd : d.Small m)
    (hp : |u*(x-a)+v*(y-b)| ≤ 1/8)
    (hq : |u*(y-b)-v*(x-a)|+m/8 < 1/2) :
    inside (Tile.mk a b (d.c*u-d.s*v) (d.c*v+d.s*u)).pose 1 (x,y) := by
  let p := u*(x-a)+v*(y-b)
  let q := u*(y-b)-v*(x-a)
  have hc := (unit_coords hd.valid.1).1
  have hm := hd.nonneg
  have hq' : |q| ≤ 1/2 := by change |q|+m/8 < 1/2 at hq; linarith
  have ax : |d.c*p+d.s*q| < 1/2 := by
    apply lt_of_le_of_lt (abs_add_le _ _)
    rw [abs_mul,abs_mul]
    have h1 := mul_le_mul hc hp (abs_nonneg _) (by norm_num)
    have h2 := mul_le_mul hd.spin hq' (abs_nonneg _) hm
    change |d.c| * |p| ≤ _ at h1
    linarith only [h1,h2,hd.limit]
  have ay : |d.c*q-d.s*p| < 1/2 := by
    apply lt_of_le_of_lt (abs_sub _ _)
    rw [abs_mul,abs_mul]
    have h1 := mul_le_mul_of_nonneg_right hc (abs_nonneg q)
    have h2 := mul_le_mul hd.spin hp (abs_nonneg _) hm
    change |q|+m/8 < 1/2 at hq
    change |d.s| * |p| ≤ _ at h2
    linarith only [h1,h2,hq]
  apply inside_tile
  · rw [show (d.c*u-d.s*v)*(x-a)+(d.c*v+d.s*u)*(y-b) = d.c*p+d.s*q by
      unfold p q;ring]
    exact ax
  · rw [show (d.c*u-d.s*v)*(y-b)-(d.c*v+d.s*u)*(x-a) = d.c*q-d.s*p by
      unfold p q;ring]
    exact ay

private theorem slider_bottom (he : Enclosed t) (g : Within ds) (hh : Height h)
    (hp : Packing (moved t h ds) 1 r) (hctl : ∀ i, (ds i).Small m) :
    bottom t - (9/8)*m ≤ h := by
  by_contra! low
  let x := t 12+(ds 6).dx
  have hp6 : closed (moved t h ds 6) 1 (x,h-1/2) := by
    rw [g.slider]
    change closed ⟨1,0,x,h⟩ 1 (x,h-1/2)
    simp only [closed,X,Y,one_mul,zero_mul,add_zero,sub_zero,abs_le]
    constructor <;> constructor <;> linarith
  apply closed_avoid (hp.2.1 6) (hp.2.2.2 6 5 (by decide)) hp6
  change inside ((ds 5).act ⟨t 10,t 11,1,0⟩).pose 1 (x,h-1/2)
  simp only [Motion.act]
  apply slider_inside (hctl 5)
  · simp only [one_mul,zero_mul,add_zero,x,abs_le]
    constructor <;> linarith only [range12 he,range10 he,(hctl 6).limit,
      abs_le.mp (hctl 6).x,abs_le.mp (hctl 5).x]
  · unfold bottom at low
    simp only [one_mul,zero_mul,sub_zero]
    rw [← lt_sub_iff_add_lt,abs_lt]
    constructor <;> linarith only [range11 he,low,hh.1,abs_le.mp (hctl 5).y,(hctl 5).limit]

private theorem slider_top (he : Enclosed t) (g : Within ds) (hh : Height h)
    (hp : Packing (moved t h ds) 1 r) (hctl : ∀ i, (ds i).Small m) :
    h ≤ top t + 2*m := by
  by_contra! high
  let x := t 12+(ds 6).dx+1/2
  have hp6 : closed (moved t h ds 6) 1 (x,h+1/2) := by
    rw [g.slider]
    simp only [closed,X,Y,one_mul,zero_mul,add_zero,sub_zero,abs_le,x]
    constructor <;> constructor <;> linarith
  apply closed_avoid (hp.2.1 6) (hp.2.2.2 6 7 (by decide)) hp6
  have hx : -0.253 ≤ x-(t 13+(ds 7).dx) ∧ x-(t 13+(ds 7).dx) ≤ -0.252 := by
    unfold x
    constructor <;> linarith only [range12 he,range13 he,(hctl 6).limit,
      abs_le.mp (hctl 6).x,abs_le.mp (hctl 7).x]
  have hy : -0.617 ≤ h+1/2-(t 14+(ds 7).dy) ∧ h+1/2-(t 14+(ds 7).dy) ≤ -0.366 := by
    constructor <;> linarith only [hh.1,hh.2,range14 he,abs_le.mp (hctl 7).y,(hctl 7).limit]
  have hu : 0 < t 23 := by linarith only [range23 he]
  have hv : 0 ≤ -t 24 := by linarith only [range24 he]
  change inside ((ds 7).act ⟨t 13,t 14,t 23,t 24⟩).pose 1 (x,h+1/2)
  simp only [Motion.act]
  apply slider_inside (hctl 7)
  · rw [abs_le]
    constructor <;> nlinarith only [hx,hy,range23 he,range24 he]
  · rw [← lt_sub_iff_add_lt,abs_lt]
    constructor
    · have atTop : t 23*(top t+1/2-t 14)-t 24*(t 12+1/2-t 13) = -1/2 := by
        unfold top
        field_simp [hu.ne']
        ring
      have dX : -2*m ≤ (ds 6).dx-(ds 7).dx := by
        linarith only [abs_le.mp (hctl 6).x,abs_le.mp (hctl 7).x]
      have margin : 1/8 ≤ t 23+2*t 24 := by linarith only [range23 he,range24 he]
      unfold x
      linarith only [atTop,mul_lt_mul_of_pos_left high hu,
        mul_le_mul_of_nonneg_left dX hv,mul_le_mul_of_nonneg_left (abs_le.mp (hctl 7).y).2 hu.le,
        mul_le_mul_of_nonneg_right margin (hctl 7).nonneg]
    · nlinarith only [hx,hy,hu,hv,(hctl 7).limit]

theorem slider_deviation_strong (he : Enclosed t) (g : Within ds) (hh : Height h)
    (hp : Packing (moved t h ds) 1 r) (m : ℝ) (hctl : ∀ i, (ds i).Small m) :
    bottom t - 2*m ≤ h ∧ h ≤ top t + 2*m := by
  exact ⟨by linarith only [slider_bottom he g hh hp hctl,(hctl 6).nonneg],
    slider_top he g hh hp hctl⟩

theorem slider_deviation (he : Enclosed t) (_hc : Contacts t) (g : Within ds)
    (hh : Height h) (hp : Packing (moved t h ds) 1 r) (m : ℝ) (hm : 0 ≤ m)
    (_hsmall : m ≤ 1/1000000) (hctl : ∀ i, (ds i).Small m) :
    bottom t - (5/2)*m ≤ h ∧ h ≤ top t + (5/2)*m := by
  constructor <;> linarith only [slider_deviation_strong he g hh hp m hctl,hm]

end
end LocalEleven
