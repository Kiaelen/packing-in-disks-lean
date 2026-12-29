module
public import FlatRows
public import QBoard

@[expose] public section
namespace LocalEleven
open ElevenRoot SquareGrid Quadratic
noncomputable section
set_option maxHeartbeats 2200000

def closeCheck (w : Box) (d i : ℤ) : Bool :=
  decide (i*d-d ≤ S*w.l ∧ S*w.r ≤ i*d+d)
def stripCheck (w : Box) : Bool :=
  decide (-98*scale*scale ≤ 100*w.l ∧ 100*w.r ≤ 98*scale*scale)
def scaled (a : Box) (x : ℝ) : Prop := a.Has (scale*x)
def squared (a : Box) (x : ℝ) : Prop := a.Has ((↑scale:ℝ)^2*x)
def sqScale : ℤ := scale*scale

variable {a b : Box} {x y : ℝ} {i d : ℤ}
lemma close_sound (hd : (0:ℝ)<d) (ha : a.Has (d*x)) (hc : closeCheck a d i = true) :
    Near i x := by
  rw [closeCheck,decide_eq_true_eq] at hc
  have h1 := (Int.cast_le (R:=ℝ)).mpr hc.1
  have h2 := (Int.cast_le (R:=ℝ)).mpr hc.2
  push_cast at h1 h2
  have h3 := mul_le_mul_of_nonneg_left ha.1 (by norm_num [S] : (0:ℝ) ≤ S)
  have h4 := mul_le_mul_of_nonneg_left ha.2 (by norm_num [S] : (0:ℝ) ≤ S)
  rw [Near,abs_le]
  constructor <;> apply le_of_mul_le_mul_right _ hd <;> linarith only [h1,h2,h3,h4]

lemma scaled.near (ha : scaled a x) (hc : closeCheck a scale i = true) :
    Near i x := close_sound scale_pos ha hc
lemma squared.near (ha : squared a x) (hc : closeCheck a sqScale i = true) :
    Near i x := by
  have hd : (↑sqScale:ℝ) = (↑scale:ℝ)^2 := by rw [sqScale,Int.cast_mul,sq]
  exact close_sound (by rw [hd]; exact pow_pos scale_pos 2) (by rw [hd]; exact ha) hc
lemma squared.strip (ha : squared a x) (hc : stripCheck a = true) :
    |x| ≤ 98/100 := by
  rw [stripCheck,decide_eq_true_eq] at hc
  have h1 := (Int.cast_le (R:=ℝ)).mpr hc.1
  have h2 := (Int.cast_le (R:=ℝ)).mpr hc.2
  push_cast at h1 h2
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_right _ (pow_pos scale_pos 2) <;>
    linarith only [h1,h2,ha.1,ha.2]
lemma scaled.plus (ha : scaled a x) (hb : scaled b y) : scaled (a.plus b) (x+y) := by
  rw [scaled,mul_add]
  exact Box.Has.plus ha hb
lemma scaled.minus (ha : scaled a x) (hb : scaled b y) : scaled (a.minus b) (x-y) := by
  rw [scaled,mul_sub]
  exact Box.Has.minus ha hb
lemma scaled.opp (ha : scaled a x) : scaled a.opp (-x) := by
  rw [scaled,mul_neg]
  exact Box.Has.opp ha
lemma scaled.twice (ha : scaled a x) : scaled a.twice (2*x) := by
  rw [scaled,mul_left_comm]
  exact Box.Has.twice ha
lemma scaled.orient (ha : scaled a x) (s : Bool) : scaled (a.orient s) (sn s*x) := by
  rw [scaled,mul_left_comm]
  exact Box.Has.orient ha s
lemma scaled.times (ha : scaled a x) (hb : scaled b y) : squared (a.times b) (x*y) := by
  rw [squared,sq,mul_mul_mul_comm]
  exact Box.Has.times ha hb
lemma squared.minus (ha : squared a x) (hb : squared b y) : squared (a.minus b) (x-y) := by
  rw [squared,mul_sub]
  exact Box.Has.minus ha hb
lemma squared.opp (ha : squared a x) : squared a.opp (-x) := by
  rw [squared,mul_neg]
  exact Box.Has.opp ha
lemma squared.twice (ha : squared a x) : squared a.twice (2*x) := by
  rw [squared,mul_left_comm]
  exact Box.Has.twice ha

def posBox (w : ℤ) : Box :=
  let g := w*(sqScale/10000000)
  ⟨g,g⟩
theorem posBox_has (w : ℤ) : squared (posBox w) ((w:ℝ)/10000000) := by
  have h : ((↑(sqScale/10000000 : ℤ) : ℝ)) = (↑scale:ℝ)^2/10000000 := by
    norm_num [sqScale,scale]
  simp only [squared,Box.Has,posBox,Int.cast_mul,h]
  constructor <;> apply le_of_eq <;> ring

def lineBox (u v : Box) (q : TileBox) (w : ℤ) : Box :=
  ((posBox w).minus ((u.times q.y).minus (v.times q.x))).twice

theorem lineBox_has {a : TileBox} {p : Tile} {u v : Box} {r s : ℝ}
    (hu : scaled u r) (hv : scaled v s) (ha : a.Good p) (w : ℤ) :
    squared (lineBox u v a w) (along r s p w) :=
  ((posBox_has w).minus ((hu.times ha.2.1).minus (hv.times ha.1))).twice

def bx (p : TileBox) (s t : Bool) := (p.u.orient s).minus (p.v.orient t)
def byy (p : TileBox) (s t : Bool) := (p.v.orient s).plus (p.u.orient t)
def ox (p : Tile) (s t : Bool) := sn s*p.u-sn t*p.v
def oy (p : Tile) (s t : Bool) := sn s*p.v+sn t*p.u

lemma bx_has {a : TileBox} {p : Tile} (ha : a.Good p) (s t : Bool) :
    scaled (bx a s t) (ox p s t) :=
  (scaled.orient ha.2.2.1 s).minus (scaled.orient ha.2.2.2 t)
lemma byy_has {a : TileBox} {p : Tile} (ha : a.Good p) (s t : Bool) :
    scaled (byy a s t) (oy p s t) :=
  (scaled.orient ha.2.2.2 s).plus (scaled.orient ha.2.2.1 t)

end
end LocalEleven
