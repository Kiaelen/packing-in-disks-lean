module
public import ChordMix

@[expose] public section

/-! ## Directed rounding for the support tests on the 1/32-degree mesh -/
namespace ElevenPilot.Chord
open Twelve Twelve.Three Real ElevenOuter ElevenPilot.Sep
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def height (x y k : ℤ) : ℤ :=
  if k < -2880 then lowForm (-x) (-y) (k+5760).toNat
  else if k < 0 then lowForm x (-y) (-k).toNat
  else if k ≤ 2880 then lowForm x y k.toNat
  else if k ≤ 5760 then lowForm (-x) y (5760-k).toNat
  else lowForm (-x) (-y) (k-5760).toNat

def H (x y k : ℤ) := projection ((x:ℝ)/100000) ((y:ℝ)/100000) (degrees k)

private theorem low {k : ℤ} (x y : ℤ) (h : 0≤k) (u : k≤2880) :
    (lowForm x y k.toNat:ℝ) ≤ 10^8*((x:ℝ)*cos (degrees k)+(y:ℝ)*sin (degrees k)) := by
  have e : degrees k = (k.toNat:ℝ)*unit := by rw [←degrees_nat,Int.toNat_of_nonneg h]
  rw [e]
  exact lowForm_le x y k.toNat (by omega)

theorem height_bound (x y k : ℤ) (hl : -5760≤k) (hu : k≤8640) :
    (height x y k:ℝ) ≤ 10000000000000 * H x y k := by
  unfold height H projection
  split
  · have h := low (k:=k+5760) (-x) (-y) (by omega) (by omega)
    rw [degrees_add,half,cos_add_pi,sin_add_pi] at h
    push_cast at h
    linarith only [h]
  split
  · have h := low (k:=-k) x (-y) (by omega) (by omega)
    rw [degrees_neg,cos_neg,sin_neg] at h
    push_cast at h
    linarith only [h]
  split
  · linarith only [low (k:=k) x y (by omega) (by omega)]
  split
  · have h := low (k:=5760-k) (-x) y (by omega) (by omega)
    rw [degrees_sub,half,cos_pi_sub,sin_pi_sub] at h
    push_cast at h
    linarith only [h]
  · have h := low (k:=k-5760) (-x) (-y) (by omega) (by omega)
    rw [degrees_sub,half,cos_sub_pi,sin_sub_pi] at h
    push_cast at h
    linarith only [h]

def lowerSin (k : ℤ) := -upperSin (-k)

theorem lower_sin {k : ℤ} (h : -2880≤k) (u : k≤2880) :
    (lowerSin k:ℝ) ≤ 100000000*sin (degrees k) := by
  have he := high_sin (k:=-k) (by omega)
  rw [degrees_neg,sin_neg] at he
  unfold lowerSin
  push_cast
  linarith only [he]

def cLow (k : ℤ) := cosLow k.toNat
def cHigh (k : ℤ) := cosHigh k.toNat
def tLow (k : ℤ) := cosLow k.toNat + sinLow k.toNat
def tHigh (k : ℤ) := cosHigh k.toNat + sinHigh k.toNat

theorem quick {k : ℤ} (h : 0≤k) (u : k≤2880) :
    (cLow k:ℝ)≤100000000*cos (degrees k) ∧ 100000000*cos (degrees k)≤cHigh k ∧
    (tLow k:ℝ)≤100000000*(cos (degrees k)+sin (degrees k)) ∧
    100000000*(cos (degrees k)+sin (degrees k))≤tHigh k ∧ 0≤degrees k ∧ degrees k≤π/2 := by
  have e : degrees k = (k.toNat:ℝ)*unit := by rw [←degrees_nat,Int.toNat_of_nonneg h]
  have hp : 0≤degrees k := zero_deg ▸ degrees_mono h
  have ht : degrees k≤π/2 := quarter ▸ degrees_mono u
  rw [e] at hp ht ⊢
  unfold cLow cHigh tLow tHigh
  have hn : k.toNat ≤ 90*32 := by omega
  have a := cosLow_le _ hn
  have b := le_cosHigh _ hn
  have c := sinLow_le _ hn
  have d := le_sinHigh _ hn
  push_cast
  exact ⟨by linarith only [a],by linarith only [b],by linarith only [a,c],
    by linarith only [b,d],hp,ht⟩

def dualAt (k h j : ℤ) : Bool :=
  let t := 2000*(h+10000000000000)+j*(10000000000000+133300*lowerSin k)
  decide (0<t ∧ (22140000000000:ℤ)^2*(2000^2+j^2) < t^2)

theorem dualAt_sound {k h j : ℤ} {a : ℝ} (hl : -2880≤k) (hu : k≤2880)
    (hj : 0≤j) (ha : (h:ℝ) ≤ 10000000000000*a) (check : dualAt k h j=true) :
    1107/500*√(1+((j:ℝ)/2000)^2)<a+1+(j:ℝ)/2000*(1+r*sin (degrees k)) := by
  let t := 2000*(h+10000000000000)+j*(10000000000000+133300*lowerSin k)
  have e : (0:ℤ)<t ∧ (22140000000000:ℤ)^2*(2000^2+j^2)<t^2 := of_decide_eq_true check
  have h1 := Int.cast_lt (R:=ℝ) |>.mpr e.1
  have h2 := Int.cast_lt (R:=ℝ) |>.mpr e.2
  push_cast at h1 h2
  have h3 : 22140000000000*2000*√(1+((j:ℝ)/2000)^2)<t := by
    by_contra! bad
    have hs := sq_sqrt (show 0≤1+((j:ℝ)/2000)^2 by positivity)
    have h4 := pow_le_pow_left₀ h1.le bad 2
    linarith only [h4,h2,hs]
  unfold t at h3
  push_cast at h3
  unfold r
  linarith only [ha,h3,mul_le_mul_of_nonneg_left (lower_sin hl hu) (Int.cast_nonneg (R:=ℝ) hj)]

end
end ElevenPilot.Chord
