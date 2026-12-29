module
public import ElevenTrig
public import ElevenReverse
@[expose] public section

/-! Fixed-point turn tests. Height arguments have scale 10^8,
angle arguments use 1/1024 degree and internal trig values use 10^10. -/
namespace ElevenPilot
namespace Turn

abbrev scale : ℤ := 10000000000
abbrev half : ℤ := 5000000000
abbrev rad : ℤ := 22138668500

def root (v : ℤ) : ℤ := Int.ofNat (Nat.sqrt v.toNat)

def axisB (t : ℤ) : ℤ :=
  let a := |t+half|+half
  root (rad*rad-a*a) + 1 - scale

def axisBranch (a b w c s : ℤ) : Bool :=
  (decide (a*c+b*s+40*scale ≤ w*scale) &&
    ((decide (b ≤ 0) && decide (-a ≤ w)) ||
     (decide (0 ≤ b) && decide (40*scale ≤ a*s-b*c)))) ||
  (decide (0 ≤ w) && decide (a*a+b*b ≤ w*w))

def axisCheck (t w c s : ℤ) : Bool :=
  let b := axisB t
  axisBranch t b w c s || axisBranch (t+scale) b w c s ||
    (decide (t ≤ 0) && decide (-scale ≤ t) && decide (b ≤ w) && decide (0 ≤ w))

def radialPoint (t : ℤ) : ℤ × ℤ :=
  let a := root (rad*rad-half*half) - (if -half ≤ t then scale else 0)
  let z := a*a+half*half
  let b := root (z-t*t)
  ((a*t+half*b)*scale / z,(a*b-half*t)*scale / z)

def radialCheck (t w c : ℤ) : Bool :=
  let u := radialPoint t
  let v := radialPoint w
  decide (c*scale+300*scale ≤ u.1*v.1-u.2*v.2)

def positiveCheck (t w : ℤ) (k : ℕ) : Bool :=
  let c := -turnCos k
  let s := turnSin k
  axisCheck t w c s && axisCheck w t c s && radialCheck t w c

def negativeCheck (t w : ℤ) (k : ℕ) : Bool :=
  let z := -(min t w)-half
  let m := root (scale*scale-z*z)
  let c := turnCos k
  let s := turnSin k
  decide ((-t-w)*scale+40*scale <
      z*(scale-c)+m*s+half*(scale+c+s))

end Turn

def checkTurn (t w lo : ℤ) : Bool :=
  decide (-115700000 ≤ t) && decide (t ≤ 115700000) &&
  decide (-115700000 ≤ w) && decide (w ≤ 115700000) &&
  if -100000000 < t+w then
    decide (lo ≤ 0) || (decide (lo.toNat ≤ 184320) && Turn.positiveCheck (t*100) (w*100) lo.toNat)
  else decide (lo ≤ 0) && decide ((-lo).toNat ≤ 184320) &&
    Turn.negativeCheck (t*100) (w*100) (-lo).toNat

end ElevenPilot
