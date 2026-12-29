module
public import PulseCover
@[expose] public section

/-!
## Integer intervals for the terminal projections

Each multiplication is enclosed by the values at the four corners.
The angular mesh is signed, measured in 1/32 of a degree.
-/
namespace ElevenPilot.Badge.Pulse
open Real Twelve Twelve.Three Pressure
set_option maxHeartbeats 2300000
set_option maxRecDepth 4096

structure Span where
  lo : ℤ
  hi : ℤ

namespace Span

def Has (a : Span) (x : ℝ) : Prop := (a.lo:ℝ) ≤ x ∧ x ≤ (a.hi:ℝ)
def minus (a : Span) : Span := ⟨-a.hi,-a.lo⟩
def plus (a b : Span) : Span := ⟨a.lo+b.lo,a.hi+b.hi⟩
def times (a b : Span) : Span :=
  let p := a.lo*b.lo
  let q := a.lo*b.hi
  let r := a.hi*b.lo
  let s := a.hi*b.hi
  ⟨min (min p q) (min r s),max (max p q) (max r s)⟩
def absmax (a : Span) : ℤ := max (-a.lo) a.hi
def absmin (a : Span) : ℤ := max 0 (max a.lo (-a.hi))

def Angle (a : Span) (v : ℝ) : Prop :=
  (a.lo:ℝ)*unit ≤ v ∧ v ≤ (a.hi:ℝ)*unit

def cosine (a : Span) : Span :=
  ⟨cosLow a.absmax.toNat,cosHigh a.absmin.toNat⟩

def sine (a : Span) : Span :=
  ⟨if a.lo < 0 then -sinHigh (-a.lo).toNat else sinLow a.lo.toNat,
   if a.hi < 0 then -sinLow (-a.hi).toNat else sinHigh a.hi.toNat⟩

def support (a : Span) : ℤ :=
  (100000000+max 100000000 (a.cosine.lo+sinLow a.absmin.toNat))*50000

variable {a b : Span} {x y v : ℝ}

private theorem cast_nat {i : ℤ} (hi : 0 ≤ i) : (i.toNat:ℝ) = (i:ℝ) := by
  rw [←Int.cast_natCast,Int.toNat_of_nonneg hi]

theorem Has.minus (ha : a.Has x) : a.minus.Has (-x) := by
  simp only [Span.Has,Span.minus,Int.cast_neg,neg_le_neg_iff]
  exact ha.symm

theorem Has.plus (ha : a.Has x) (hb : b.Has y) : (a.plus b).Has (x+y) := by
  simp only [Span.Has,Span.plus,Int.cast_add]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

theorem Has.times (ha : a.Has x) (hb : b.Has y) : (a.times b).Has (x*y) := by
  simp only [Span.Has,Span.times,Int.cast_min,Int.cast_max,Int.cast_mul]
  have lin (t : ℝ) : min ((a.lo:ℝ)*t) ((a.hi:ℝ)*t) ≤ x*t ∧
      x*t ≤ max ((a.lo:ℝ)*t) ((a.hi:ℝ)*t) := by
    rcases le_total 0 t with ht|ht
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right ha.1 ht),
       (mul_le_mul_of_nonneg_right ha.2 ht).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right ha.2 ht),
       (mul_le_mul_of_nonpos_right ha.1 ht).trans (le_max_left _ _)⟩
  constructor
  · rcases le_total 0 x with hx|hx
    · exact le_trans (le_min
        ((min_le_left _ _).trans (min_le_left _ _))
        ((min_le_right _ _).trans (min_le_left _ _)))
        ((lin _).1.trans (mul_le_mul_of_nonneg_left hb.1 hx))
    · exact le_trans (le_min
        ((min_le_left _ _).trans (min_le_right _ _))
        ((min_le_right _ _).trans (min_le_right _ _)))
        ((lin _).1.trans (mul_le_mul_of_nonpos_left hb.2 hx))
  · rcases le_total 0 x with hx|hx
    · exact le_trans ((mul_le_mul_of_nonneg_left hb.2 hx).trans (lin _).2)
        (max_le ((le_max_right _ _).trans (le_max_left _ _))
          ((le_max_right _ _).trans (le_max_right _ _)))
    · exact le_trans ((mul_le_mul_of_nonpos_left hb.1 hx).trans (lin _).2)
        (max_le ((le_max_left _ _).trans (le_max_left _ _))
          ((le_max_left _ _).trans (le_max_right _ _)))

theorem Has.abs (ha : a.Has x) : |x| ≤ (a.absmax:ℝ) := by
  simp only [absmax,Int.cast_max,Int.cast_neg]
  rw [abs_le]
  constructor
  · linarith only [ha.1,le_max_left (-(a.lo:ℝ)) (a.hi:ℝ)]
  · exact ha.2.trans (le_max_right _ _)

theorem Angle.absolute (ha : a.Angle v) (hz : a.absmax ≤ 2880) :
    a.absmin.toNat ≤ 2880 ∧ a.absmax.toNat ≤ 2880 ∧
    (a.absmin.toNat:ℝ)*unit ≤ |v| ∧ |v| ≤ (a.absmax.toNat:ℝ)*unit := by
  obtain ⟨h₁,h₂⟩ := ha
  have hh : a.lo ≤ a.hi := Int.cast_le.mp (le_of_mul_le_mul_right (h₁.trans h₂) unit_pos)
  have hb : a.absmin ≤ 2880 := by unfold absmin;unfold absmax at hz;omega
  refine ⟨by omega,by omega,?_,?_⟩
  · rw [cast_nat (show 0 ≤ a.absmin from le_max_left _ _)]
    simp only [absmin,Int.cast_max,Int.cast_zero,Int.cast_neg]
    rw [max_mul_of_nonneg _ _ unit_pos.le,max_mul_of_nonneg _ _ unit_pos.le,
      zero_mul]
    exact max_le (abs_nonneg _) (max_le (h₁.trans (le_abs_self _))
      (by linarith only [h₂,neg_le_abs v]))
  · rw [cast_nat (show 0 ≤ a.absmax by unfold absmax;omega)]
    rw [absmax,Int.cast_max,Int.cast_neg]
    have h₃ := mul_le_mul_of_nonneg_right (le_max_left (-(a.lo:ℝ)) (a.hi:ℝ)) unit_pos.le
    have h₄ := mul_le_mul_of_nonneg_right (le_max_right (-(a.lo:ℝ)) (a.hi:ℝ)) unit_pos.le
    exact abs_le.mpr ⟨by linarith only [h₁,h₃],by linarith only [h₂,h₄]⟩

theorem Angle.cosine (ha : a.Angle v) (hz : a.absmax ≤ 2880) :
    a.cosine.Has (10^8*cos v) := by
  obtain ⟨hl,hu,h₁,h₂⟩ := ha.absolute hz
  have hh := angle_limit hu
  have h₃ := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg v) (by linarith only [hh,pi_pos]) h₂
  have h₄ := cos_le_cos_of_nonneg_of_le_pi
    (mul_nonneg (by positivity : 0 ≤ (a.absmin.toNat:ℝ)) unit_pos.le)
    (by linarith only [hh,h₂,pi_pos]) h₁
  rw [cos_abs] at h₃ h₄
  exact ⟨by change (cosLow _:ℝ) ≤ _;linarith only [h₃,cosLow_le _ hu],
    by change _ ≤ (cosHigh _:ℝ);linarith only [h₄,le_cosHigh _ hl]⟩

private theorem unsigned (i : ℤ) (h : -2880 ≤ i) (hu : i ≤ 2880) :
    ((if i < 0 then -sinHigh (-i).toNat else sinLow i.toNat : ℤ):ℝ) ≤
      10^8*sin ((i:ℝ)*unit) ∧
    10^8*sin ((i:ℝ)*unit) ≤
      ((if i < 0 then -sinLow (-i).toNat else sinHigh i.toNat : ℤ):ℝ) := by
  by_cases hi : i < 0
  · rw [ite_eq_left hi,ite_eq_left hi,Int.cast_neg,Int.cast_neg]
    have hl := sinLow_le (-i).toNat (by omega)
    have hh := le_sinHigh (-i).toNat (by omega)
    rw [cast_nat (by omega),Int.cast_neg,neg_mul,sin_neg] at hl hh
    constructor <;> linarith only [hl,hh]
  · rw [ite_eq_right hi,ite_eq_right hi]
    have hl := sinLow_le i.toNat (by omega)
    have hh := le_sinHigh i.toNat (by omega)
    rw [cast_nat (by omega)] at hl hh
    exact ⟨hl,hh⟩

theorem Angle.sine (ha : a.Angle v) (hz : a.absmax ≤ 2880) :
    a.sine.Has (10^8*sin v) := by
  obtain ⟨h₁,h₂⟩ := ha
  have hh : a.lo ≤ a.hi := Int.cast_le.mp (le_of_mul_le_mul_right (h₁.trans h₂) unit_pos)
  unfold absmax at hz
  have hl := unsigned a.lo (by omega) (by omega)
  have hu := unsigned a.hi (by omega) (by omega)
  have h₃ := mul_le_mul_of_nonneg_right
    (show ((-2880:ℤ):ℝ) ≤ a.lo by exact_mod_cast (show -2880 ≤ a.lo by omega)) unit_pos.le
  have h₄ := mul_le_mul_of_nonneg_right
    (show (a.hi:ℝ) ≤ ((2880:ℤ):ℝ) by exact_mod_cast (show a.hi ≤ 2880 by omega)) unit_pos.le
  push_cast at h₃ h₄
  have h₅ : -(π/2) ≤ a.lo*unit := by linarith only [h₃,angle_unit]
  have h₆ : a.hi*unit ≤ π/2 := by linarith only [h₄,angle_unit]
  unfold Span.sine Has
  dsimp only
  exact ⟨by linarith only [hl.1,sin_le_sin_of_le_of_le_pi_div_two h₅ (h₂.trans h₆) h₁],
    by linarith only [hu.2,sin_le_sin_of_le_of_le_pi_div_two (h₅.trans h₁) h₆ h₂]⟩

theorem Angle.support (ha : a.Angle v) (hz : a.absmax ≤ 2880) :
    (a.support:ℝ) ≤ 10^13*((1+|cos v|+|sin v|)/2) := by
  obtain ⟨hl,hu,h₁,_⟩ := ha.absolute hz
  have hn := mul_nonneg (show 0 ≤ (a.absmin.toNat:ℝ) by positivity) unit_pos.le
  have hh := (ha.absolute hz).2.2.2.trans (angle_limit hu)
  have hs := sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hn,pi_pos]) hh h₁
  have h₃ : sin |v| ≤ |sin v| := by
    rcases le_total 0 v with hv|hv
    · rw [abs_of_nonneg hv];exact le_abs_self _
    · rw [abs_of_nonpos hv,sin_neg];exact neg_le_abs _
  unfold Span.support
  push_cast
  rcases max_choice (100000000:ℝ) ((a.cosine.lo:ℝ)+sinLow a.absmin.toNat) with he|he
  · rw [he];linarith only [tax_min v]
  · rw [he]
    linarith only [(ha.cosine hz).1,le_abs_self (cos v),hs,h₃,sinLow_le _ hl]

end Span
end ElevenPilot.Badge.Pulse
