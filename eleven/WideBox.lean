module
public import RowIntervals

@[expose] public section
namespace LocalEleven
open ElevenRoot SquareGrid
noncomputable section
set_option maxHeartbeats 2200000

variable {a b c : Box} {x y z : ℝ} {i k : ℤ}

theorem squared.plus (ha : squared a x) (hb : squared b y) : squared (a.plus b) (x+y) := by
  rw [squared,mul_add]; exact Box.Has.plus ha hb

def times19 (a : Box) := Box.mk (19*a.l) (19*a.r)
theorem scaled.round19 (ha : scaled a x) (hc : closeCheck (times19 a) (10*scale) i = true) :
    Near i (1.9*x) := by
  have h : (0:ℝ)<((10*scale:ℤ):ℝ) := by push_cast; linarith only [scale_pos]
  apply close_sound h _ hc
  simp only [Box.Has,times19,Int.cast_mul,Int.cast_ofNat]
  constructor <;> linarith only [ha.1,ha.2]

def adjust (a : Box) (k : ℤ) : Box :=
  ⟨500*a.l+k*sqScale,500*a.r+k*sqScale⟩

theorem squared.half (ha : squared a x) (hc : closeCheck (adjust a k) (1000*sqScale) i = true) :
    Near i (x/2+(k:ℝ)/1000) := by
  have h : (0:ℝ)<((1000*sqScale:ℤ):ℝ) := by
    simp only [sqScale,Int.cast_mul,Int.cast_ofNat]
    have := scale_pos
    positivity
  apply close_sound h _ hc
  simp only [Box.Has,adjust,sqScale,Int.cast_mul,Int.cast_ofNat,Int.cast_add]
  constructor <;> linarith only [ha.1,ha.2]

def magnitude (a : Box) := max (-a.l) a.r
theorem mag {y : ℝ} (ha : a.Has y) : |y| ≤ (magnitude a:ℝ) := by
  simp only [magnitude,Int.cast_max,Int.cast_neg]
  rw [abs_le]
  constructor
  · linarith only [ha.1,le_max_left (-(a.l:ℝ)) (a.r:ℝ)]
  · exact ha.2.trans (le_max_right _ _)

def sliceCheck (a b c : Box) : Bool :=
  decide (10000*magnitude a+625*(magnitude b+magnitude c)*scale ≤ 9676*sqScale)
theorem slice_limit (ha : squared a x) (hb : scaled b y) (hc : scaled c z)
    (hd : sliceCheck a b c = true) : |x|+(|y|+|z|)/16 ≤ 0.9676 := by
  rw [sliceCheck,decide_eq_true_eq] at hd
  have h1 := (Int.cast_le (R:=ℝ)).mpr hd
  simp only [sqScale,Int.cast_mul,Int.cast_add,Int.cast_ofNat] at h1
  have h2 := mag (show a.Has ((↑scale:ℝ)^2*x) from ha)
  have h3 := mag (show b.Has (scale*y) from hb)
  have h4 := mag (show c.Has (scale*z) from hc)
  rw [abs_mul,abs_of_pos (pow_pos scale_pos 2)] at h2
  rw [abs_mul,abs_of_pos scale_pos] at h3 h4
  apply le_of_mul_le_mul_right _ (pow_pos scale_pos 2)
  linarith only [h1,h2,mul_le_mul_of_nonneg_right (add_le_add h3 h4) scale_pos.le]

def checkBound (a : Box) (k : ℤ) : Bool := decide (100*magnitude a ≤ k*sqScale)
theorem squared.bound (ha : squared a x) (hc : checkBound a k = true) :
    |x| ≤ (k:ℝ)/100 := by
  rw [checkBound,decide_eq_true_eq] at hc
  have h1 := (Int.cast_le (R:=ℝ)).mpr hc
  simp only [sqScale,Int.cast_mul,Int.cast_ofNat] at h1
  have h2 := mag (show a.Has ((↑scale:ℝ)^2*x) from ha)
  rw [abs_mul,abs_of_pos (pow_pos scale_pos 2)] at h2
  apply le_of_mul_le_mul_right _ (pow_pos scale_pos 2)
  linarith only [h1,h2]

end
end LocalEleven
