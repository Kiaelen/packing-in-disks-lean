module
public import Pressure
public import ElevenRebate
public import TurnCheck
@[expose] public section

/-! ## A rectangular bound proving all four transitions

Each tile supplies one turn check. The phase correction permits a
single lower bound at a corner to control a whole rectangle.
-/
namespace ElevenPilot.Pressure
open Real Twelve StarterPanel
set_option maxHeartbeats 1700000

structure Arch where
  lo : ℤ
  neg : ℤ
  p : ℤ
  q : ℤ
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  h : ℤ

def Arch.bound (x y : Arch) : ℤ :=
  x.p+y.q+max (max (y.e-x.a) (y.f-x.b)) (max (y.g-x.c) (y.h-x.d))

def Arch.test (x y : Arch) := checkTurn x.lo y.neg (max (-92160) (x.bound y))

def Arch.check (x : Arch) : Bool :=
  decide (-115700000 ≤ x.lo ∧ -115700000 ≤ x.neg) &&
  Rebate.up x.lo x.p && Rebate.up x.neg x.q

def Arch.wrap (x y : Arch) : Bool :=
  decide (x.lo ≤ y.lo ∧ x.neg ≤ y.neg ∧
    x.a ≤ y.a ∧ x.b ≤ y.b ∧ x.c ≤ y.c ∧ x.d ≤ y.d ∧
    y.e ≤ x.e ∧ y.f ≤ x.f ∧ y.g ≤ x.g ∧ y.h ≤ x.h)

noncomputable section
def tick (k : ℤ) : ℝ := (k:ℝ)*turnUnit
def level (k : ℤ) : ℝ := (k:ℝ)/10^8

theorem tick_mono {a b : ℤ} (h : a ≤ b) : tick a ≤ tick b :=
  mul_le_mul_of_nonneg_right (Int.cast_le.mpr h) turnUnit_pos.le

theorem level_mono {a b : ℤ} (h : a ≤ b) : level a ≤ level b :=
  div_le_div_of_nonneg_right (Int.cast_le.mpr h) (by positivity)

structure Arch.Contains (v : Arch) (price : ℝ → ℝ) (t : ℝ) (x : Rates) : Prop where
  low : level v.lo ≤ t
  neg : level v.neg ≤ -t
  first : -1/2 < t → tick v.a ≤ -price t + phase R t
  second : tick v.b ≤ x.one + phase R t
  third : tick v.c ≤ x.two + phase R t
  last : tick v.d ≤ (x.one + x.three)/2 + phase R t
  one : x.one - phase R (-t) ≤ tick v.e
  two : x.two - phase R (-t) ≤ tick v.f
  three : x.three - phase R (-t) ≤ tick v.g
  four : x.four - phase R (-t) ≤ tick v.h

variable {price : ℝ → ℝ} {t w : ℝ} {x y : Rates} {v u : Arch}

theorem Arch.Contains.raise (hx : v.Contains price t x) (h : u.wrap v = true) :
    u.Contains price t x := by
  rw [wrap,decide_eq_true_eq] at h
  obtain ⟨a,b,c,d,e,f,g,i,j,k⟩ := h
  exact ⟨(level_mono a).trans hx.low,(level_mono b).trans hx.neg,
    fun he => (tick_mono c).trans (hx.first he),(tick_mono d).trans hx.second,
    (tick_mono e).trans hx.third,(tick_mono f).trans hx.last,hx.one.trans (tick_mono g),
    hx.two.trans (tick_mono i),hx.three.trans (tick_mono j),hx.four.trans (tick_mono k)⟩

private theorem lower {t : ℤ} (h : -115700000 ≤ t) : -1157/1000 ≤ level t := by
  have h₁ : (-115700000:ℝ) ≤ t := by exact_mod_cast h
  unfold level
  linarith only [h₁]

theorem transition (hx : v.Contains price t x) (hy : u.Contains price w y)
    (cv : v.check = true) (cu : u.check = true) (ct : v.test u = true)
    {o : Square} {a b : ℝ} (ho : Normalized o) (oo : ¬Inner o) (hf : o.far ≤ R^2)
    (hi : Incoming o a t) (he : Outgoing o b w) : Step price t a b x y := by
  simp only [Arch.check,Bool.and_eq_true,decide_eq_true_eq] at cv cu
  have h₁ : TurnBound R (level v.lo) (level u.neg) (tick (v.bound u)) :=
    TurnBound.weaken (checkTurn_sound ct) le_rfl le_rfl (tick_mono (le_max_right _ _))
  have h₃ := TurnBound.apply (TurnBound.raise h₁ (by norm_num [R]) (by norm_num [R])
    (lower cv.1.1.1) (lower cu.1.1.2) hx.low hy.neg) ho oo hf hi he le_rfl le_rfl
  have h₄ := Rebate.up_ok cv.1.2
  have h₅ := Rebate.up_ok cu.2
  have gain : tick (v.bound u) - tick v.p - tick u.q + phase R t + phase R (-w) ≤ b-a := by
    unfold tick level at *
    linarith only [h₃,h₄,h₅]
  have f (z i : ℤ)
      (hz : z-i ≤ max (max (u.e-v.a) (u.f-v.b)) (max (u.g-v.c) (u.h-v.d))) :
      tick z - tick i + phase R t + phase R (-w) ≤ b-a := by
    apply le_trans _ gain
    have hh := tick_mono (show v.p+u.q+(z-i) ≤ v.bound u from add_le_add le_rfl hz)
    unfold tick at hh ⊢
    rw [Int.cast_add,Int.cast_add,Int.cast_sub,add_mul,add_mul,sub_mul] at hh
    linarith only [hh]
  have h₆ := f u.e v.a (le_trans (le_max_left _ _) (le_max_left _ _))
  have h₇ := f u.f v.b (le_trans (le_max_right _ _) (le_max_left _ _))
  have h₈ := f u.g v.c (le_trans (le_max_left _ _) (le_max_right _ _))
  have h₉ := f u.h v.d (le_trans (le_max_right _ _) (le_max_right _ _))
  constructor
  · intro h
    linarith only [hx.first h,hy.one,h₆]
  · linarith only [hx.second,hy.two,h₇]
  · linarith only [hx.third,hy.three,h₈]
  · linarith only [hx.last,hy.four,h₉]

end
end ElevenPilot.Pressure
