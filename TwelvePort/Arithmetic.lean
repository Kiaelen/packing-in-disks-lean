module

public import Batteries.Data.Nat.Basic

@[expose] public section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

-- Arithmetic.lean
section
/-! Fixed-point algorithms shared between the numerical certificates and their proofs. -/
namespace Twelve

/- Bisection -/
namespace Ang
def qr (m n d : Nat) (up : Bool) : Nat :=
  min m (n/d + if up then 1 else 0)
def go (m : Nat) : Nat → Nat → Bool → Nat
  | 0, _, up => if up then 1 else 0
  | k+1, i, up =>
    if 2*i ≤ m then go m k (qr m (4*i*(m-i)) m up) up
    else 2^(k+1) - go m k (qr m (4*i*(m-i)) m (!up)) (!up)
end Ang

/- Directed -/
namespace Ang
def fastState (m k : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat)
    (fun _ bit => bit)
    (fun n f j bit =>
      let z := Nat.div (Nat.mul (Nat.mul 4 j) (Nat.sub m j)) m
      bif Nat.ble (Nat.mul 2 j) m then f (Nat.sub m (Nat.sub m (Nat.add z bit))) bit
      else Nat.sub (Nat.pow 2 (Nat.succ n))
        (f (Nat.sub m (Nat.sub m (Nat.add z (Nat.sub 1 bit)))) (Nat.sub 1 bit))) k

def fastGo (m k i : Nat) (up : Bool) : Nat :=
  fastState m k i (bif up then 1 else 0)

def estimate (m k a r : Nat) (up : Bool) :=
  if a ≥ r then 2^k else fastGo m k (qr m (a*a*m) (r*r) up) up
end Ang

/- Span -/
namespace Ang
def scale : Nat := 10^16
def base : Nat := 10^36
def mid : Nat := 5*10^15
end Ang

/- Rect -/
namespace Ang
structure Ends where
  low : Nat
  high : Nat
def posE (k r l u : Nat) : Ends :=
  ⟨estimate base k (u-mid) r true, estimate base k (l+mid) r false⟩
def negE (k r u : Nat) : Ends :=
  ⟨0, estimate base k (mid-u) r false⟩
def oneQ (k : Nat) (x y : Ends) : Nat :=
  min (min (x.high+y.high - 2^k) (2^k - (x.low+y.low)))
      (min (x.high-x.low) (y.high-y.low))
def rectScore (k r l u v w : Nat) :=
  let a := posE k r l u
  let b := posE k r v w
  let c := negE k r u
  let d := negE k r w
  oneQ k a b + (oneQ k b c + (oneQ k c d + oneQ k d a))
end Ang

/- First -/
namespace Ang
def unit : Nat := 10^14
def evalA (k l u v w : Nat) : Nat :=
  2955235135 * rectScore k (20*unit) l u v w +
    622377870 * rectScore k (44*unit) l u v w +
    11086314513 * rectScore k (54*unit) l u v w +
    542913401 * rectScore k (56*unit) l u v w +
    11727426578 * rectScore k (123*unit) l u v w +
    21615044889 * rectScore k (128*unit) l u v w +
    7723453843 * rectScore k (136*unit) l u v w +
    13129167069 * rectScore k (140*unit) l u v w +
    7285467437 * rectScore k (144*unit) l u v w +
    4865329067 * rectScore k (149*unit) l u v w +
    16952833841 * rectScore k (154*unit) l u v w +
    2769430190 * rectScore k (160*unit) l u v w +
    3204398918 * rectScore k (166*unit) l u v w
def safeA (k l u v w : Nat) : Bool :=
  decide (119147753785 * 2^k < 3 * evalA k l u v w +
    (if u*u + w*w ≤ scale*scale then 4 * 14668361034 * 2^k else 0))
end Ang

/- Cover -/
namespace Ang
structure Box where
  l : Nat
  u : Nat
  v : Nat
  w : Nat
deriving Repr
def root : Box := ⟨0, 168*unit, 0, 109*unit⟩
def outside (B : Box) : Bool := decide (B.u < B.v ∨
  5*scale*scale < (B.l+mid)*(B.l+mid)+(B.v+mid)*(B.v+mid))
def left (B : Box) : Box :=
  if B.w-B.v ≤ B.u-B.l then {B with u := (B.l+B.u)/2}
  else {B with w := (B.v+B.w)/2}
def right (B : Box) : Box :=
  if B.w-B.v ≤ B.u-B.l then {B with l := (B.l+B.u)/2}
  else {B with v := (B.v+B.w)/2}
def visit (f : Box → Bool) : Nat → Box → Bool
  | 0,B => outside B || f B
  | n+1,B => outside B || f B || (visit f n (left B) && visit f n (right B))
def nodeA (B : Box) := safeA 15 B.l B.u B.v B.w
end Ang

/- Interval -/
structure IV where
  lo : Int
  hi : Int
  deriving Repr, DecidableEq

/- Interval -/
namespace IV
open Ang
def D : Int := Ang.scale
def lit (n : Int) : IV := ⟨n,n⟩
def num (n : Int) : IV := lit (n*D)
def neg (A : IV) : IV := ⟨-A.hi,-A.lo⟩
def plus (A B : IV) : IV := ⟨A.lo+B.lo,A.hi+B.hi⟩
def sub (A B : IV) := A.plus B.neg
def join (A B : IV) : IV := ⟨min A.lo B.lo,max A.hi B.hi⟩
def mulRef (A B : IV) : IV :=
  let p := A.lo * B.lo
  let q := A.lo * B.hi
  let r := A.hi * B.lo
  let s := A.hi * B.hi
  ⟨(min (min p q) (min r s)) / D,(max (max p q) (max r s)) / D + 1⟩
def lowI (x y : Int) : Int :=
  match x, y with
  | .ofNat a, .ofNat b => .ofNat (Nat.sub a (Nat.sub a b))
  | .negSucc a, .negSucc b => .negSucc (Nat.add a (Nat.sub b a))
  | .negSucc _, .ofNat _ => x
  | .ofNat _, .negSucc _ => y

def highI (x y : Int) : Int :=
  match x, y with
  | .ofNat a, .ofNat b => .ofNat (Nat.add a (Nat.sub b a))
  | .negSucc a, .negSucc b => .negSucc (Nat.sub a (Nat.sub a b))
  | .negSucc _, .ofNat _ => y
  | .ofNat _, .negSucc _ => x

def fastMul (A B : IV) : IV :=
  let p := Int.mul A.lo B.lo
  let q := Int.mul A.lo B.hi
  let r := Int.mul A.hi B.lo
  let s := Int.mul A.hi B.hi
  ⟨Int.ediv (lowI (lowI p q) (lowI r s)) D,
    Int.add (Int.ediv (highI (highI p q) (highI r s)) D) 1⟩

def mul (A B : IV) := fastMul A B

def inv (A : IV) : IV := ⟨(D*D)/A.hi,(D*D)/A.lo+1⟩
def quot (A B : IV) := A.mul B.inv
def sq (A : IV) := A.mul A
def rtN (n : Int) : Int := Nat.sqrt (n*D).toNat
def root (A : IV) : IV := ⟨rtN A.lo,rtN A.hi+1⟩
end IV

/- FastRoot -/
namespace IV
open Ang
def checkedSqrt (n z : Nat) : Nat :=
  if z*z ≤ n then
    if n < (z+1)*(z+1) then z else n.sqrt
  else
    if (z-1)*(z-1) ≤ n then z-1 else n.sqrt
def sqrtProposal (n : Nat) : Nat :=
  let z := 2 ^ ((n.log2 + 1) / 2)
  let z := Nat.div (Nat.add z (Nat.div n z)) 2
  let z := Nat.div (Nat.add z (Nat.div n z)) 2
  let z := Nat.div (Nat.add z (Nat.div n z)) 2
  let z := Nat.div (Nat.add z (Nat.div n z)) 2
  Nat.div (Nat.add z (Nat.div n z)) 2
def fastRtN (a : Int) : Int :=
  let n := (a*D).toNat
  checkedSqrt n (sqrtProposal n)
def fastRoot (A : IV) : IV := ⟨fastRtN A.lo, fastRtN A.hi + 1⟩
end IV

/- TrigIV -/
namespace IV
open Ang
def halfπ : IV := ⟨15707963267948966,15707963267948967⟩
def rawTheta (n r : Nat) : IV :=
  ⟨(estimate base 46 n r false * D) / 2^46, (estimate base 46 n r true * D) / 2^46 + 1⟩
def angle1 (n : Int) (r : Nat) :=
  if n < 0 then (rawTheta (-n).toNat r).neg else rawTheta n.toNat r
def angle (A : IV) (r : Nat) :=
  (IV.mk (angle1 A.lo r).lo (angle1 A.hi r).hi).mul halfπ
end IV

/- Affine -/
structure AF where
  c : IV
  dx : IV
  dy : IV
  deriving Repr

/- Affine -/
namespace AF
open Ang
def const (c : IV) : AF := ⟨c,IV.num 0,IV.num 0⟩
def add (A B : AF) : AF := ⟨A.c.plus B.c,A.dx.plus B.dx,A.dy.plus B.dy⟩
def neg (A : AF) : AF := ⟨A.c.neg,A.dx.neg,A.dy.neg⟩
def sub (A B : AF) := A.add B.neg
def join (A B : AF) : AF := ⟨A.c.join B.c,A.dx.join B.dx,A.dy.join B.dy⟩
def weight (w : IV) (A : AF) : AF := ⟨w.mul A.c,w.mul A.dx,w.mul A.dy⟩
def spread (x : IV) : Int := max (-x.lo) x.hi
def range (A : AF) : IV :=
  let d := spread A.dx + spread A.dy
  ⟨A.c.lo - d,A.c.hi + d⟩
def mul (A B : AF) : AF :=
  ⟨A.c.mul B.c, (A.dx.mul B.range).plus (A.c.mul B.dx),
    (A.dy.mul B.range).plus (A.c.mul B.dy)⟩
def sq (A : AF) := A.mul A
def lift (A : AF) (f d : IV) : AF := ⟨f,d.mul A.dx,d.mul A.dy⟩
end AF

/- LinTrig -/
namespace AF
open Ang
def radic (A : IV) (r : Nat) := (IV.lit (r:Int)).sq.sub A.sq
def valPrim (A : IV) (r : Nat) :=
  (((IV.lit (r:Int)).sq.mul (A.angle r)).plus
    (A.mul (radic A r).fastRoot)).mul (IV.lit 5000000000000000)
def asinA (X : AF) (r : Nat) : AF :=
  let V := radic X.range r
  if 0 < V.lo ∧ 0 < V.fastRoot.lo then X.lift (X.c.angle r) V.fastRoot.inv
  else const (X.range.angle r)
def primA (X : AF) (r : Nat) : AF :=
  X.lift (valPrim X.c r) (radic X.range r).fastRoot
end AF

/- GlobalCornerBase -/
namespace AF
open Ang
def nearAbs (A : IV) : Int := max 0 (max A.lo (-A.hi))
def bySign (X : AF) (f : AF → AF) : AF :=
  if 0 ≤ X.range.lo then f X
  else if X.range.hi ≤ 0 then (f X.neg).neg
  else (f X).join (f X.neg).neg
def curved (X Y C : AF) (f : AF → AF) : AF :=
  X.bySign fun U => Y.bySign fun V => ((f U).add (f V)).sub C
def corner (X Y : AF) (r : Nat) (flat C : AF) (f : AF → AF) : AF :=
  if (r:Int) ≤ X.range.lo then f Y
  else if (r:Int) ≤ Y.range.lo then f X
  else if X.range.hi ≤ -(r:Int) then (f Y).neg
  else if Y.range.hi ≤ -(r:Int) then (f X).neg
  else if spread X.range ^ 2 + spread Y.range ^ 2 ≤ (r:Int) ^ 2 then flat
  else if (r:Int) ^ 2 < nearAbs X.range ^ 2 + nearAbs Y.range ^ 2 then curved X Y C f
  else flat.join (curved X Y C f)
end AF

/- GlobalCorner -/
namespace AF
open Ang
def quadrantArea (r : Nat) : IV :=
  ((IV.lit r).sq.mul IV.halfπ).mul (IV.lit 5000000000000000)
def arcK (X Y : AF) (r : Nat) : AF :=
  corner X Y r (const (IV.num 0)) (const IV.halfπ) (fun U => U.asinA r)
def areaK (X Y : AF) (r : Nat) : AF :=
  corner X Y r (X.mul Y) (const (quadrantArea r)) (fun U => U.primA r)
end AF

/- GlobalScore -/
namespace AF
open Ang
def halfUnit : AF := const (IV.lit 5000000000000000)
def fourAF (K : AF → AF → AF) (X Y : AF) : AF :=
  let a := X.add halfUnit
  let b := X.sub halfUnit
  let c := Y.add halfUnit
  let d := Y.sub halfUnit
  (((K a c).add (K b d)).sub (K b c)).sub (K a d)
def centi (n : Nat) := n * 100000000000000
def arcSample (X Y : AF) (n : Nat) : AF :=
  fourAF (fun U V => arcK U V (centi n)) X Y
def diskSample (X Y : AF) (n : Nat) : AF :=
  fourAF (fun U V => areaK U V (centi n)) X Y
def coeffB (n : Int) : IV := IV.lit (n * 1000000)
def weight57 : IV := ⟨1371954033216349, 1371954033216350⟩
def weight127 : IV := ⟨2742821951921687, 2742821951921688⟩
def scoreAF (X Y : AF) : AF :=
  (((((weight weight57 (arcSample X Y 57)).add
    (weight (coeffB 361436280) (arcSample X Y 58))).add
    ((weight (coeffB 163219433) (arcSample X Y 70)).add
    (weight (coeffB 1244173606) (arcSample X Y 124)))).add
    (((weight (coeffB 66099880) (arcSample X Y 125)).add
    (weight weight127 (arcSample X Y 127))).add
    ((weight (coeffB 269370551) (arcSample X Y 128)).add
    ((weight (coeffB 349325112) (arcSample X Y 132)).add
    (weight (coeffB 3738938098) (diskSample X Y 18)))))).add
    ((((weight (coeffB 76935855) (diskSample X Y 95)).add
    (weight (coeffB 191269751) (diskSample X Y 97))).add
    ((weight (coeffB (-239953142)) (diskSample X Y 98)).add
    (weight (coeffB 32624977) (diskSample X Y 99)))).add
    (((weight (coeffB (-265679889)) (diskSample X Y 105)).add
    (weight (coeffB 300520443) (diskSample X Y 110))).add
    ((weight (coeffB (-144343689)) (diskSample X Y 112)).add
    ((weight (coeffB (-8279523065)) (diskSample X Y 113)).add
    (weight (coeffB 13368422375) (diskSample X Y 114)))))))
end AF

/- AFInputs -/
namespace AF
open Ang
def inputMid (l h : Nat) := (l+h)/2
def inputRadius (l h : Nat) := (h-l+1)/2
def vx (l h : Nat) : AF :=
  ⟨IV.lit (inputMid l h), IV.lit (inputRadius l h), IV.num 0⟩
def vy (l h : Nat) : AF :=
  ⟨IV.lit (inputMid l h), IV.num 0, IV.lit (inputRadius l h)⟩
def curveHalf : IV := IV.lit Ang.mid
def curveHeight (I : IV) : IV :=
  ((IV.num 5).sub (I.plus curveHalf).sq).fastRoot
def curve (Y : AF) : AF :=
  let R := curveHeight Y.range
  let C := curveHeight Y.c
  if 0 < R.lo then
    Y.lift (C.sub curveHalf)
      (((Y.range.plus curveHalf).plus (Y.c.plus curveHalf)).neg.quot (R.plus C))
  else const (R.sub curveHalf)
end AF

/- ScoreLimit -/
namespace AF
open Ang
def targetP : Int := 8924536956500000
def targetT : Int := 3391713156100000
def aboveP (X Y : AF) := decide (targetP < (scoreAF X Y).range.lo)
def aboveT (X Y : AF) := decide (targetT < (scoreAF X Y).range.lo)
def centerT := const (IV.lit 15000000000000000)
end AF

/- CheckCore -/
namespace Ang
open AF
def inCentral (B : Box) : Prop :=
  495*10^13 ≤ B.l ∧ B.u ≤ 505*10^13 ∧ 495*10^13 ≤ B.v ∧ B.w ≤ 505*10^13
instance (B : Box) : Decidable (inCentral B) := by unfold inCentral; infer_instance
def nodeC (B : Box) : Bool :=
  if inCentral B then true
  else if scale*scale < B.l*B.l+B.v*B.v then
    if 90*unit ≤ B.l then true else aboveT (vx B.l B.u) (vy B.v B.w)
  else aboveP (vx B.l B.u) (vy B.v B.w)
end Ang

/- CheckEdge -/
namespace Ang
def nodeE (v w : Nat) : Bool :=
  decide (495 * 10^13 ≤ v ∧ w ≤ 505 * 10^13) ||
    AF.aboveT (AF.curve (AF.vy v w)) (AF.vy v w)
end Ang
end Twelve

namespace Twelve.Ang

/-- A typed tree of boxes. Each split forces both exact subboxes. -/
inductive Checked (f : Box → Bool) : Box → Prop where
  | leaf {B : Box} : (outside B || f B) = true → Checked f B
  | branch {B : Box} : Checked f (left B) → Checked f (right B) → Checked f B

  | cutX {B : Box} (t : Nat) : Checked f {B with u := t} → Checked f {B with l := t} → Checked f B
  | cutY {B : Box} (t : Nat) : Checked f {B with w := t} → Checked f {B with v := t} → Checked f B

inductive CheckedE : Nat → Nat → Prop where
  | leaf {v w : Nat} : nodeE v w = true → CheckedE v w
  | branch {v w : Nat} : CheckedE v ((v+w)/2) → CheckedE ((v+w)/2) w → CheckedE v w
  | cut {v w : Nat} (t : Nat) : CheckedE v t → CheckedE t w → CheckedE v w
end Twelve.Ang
end

