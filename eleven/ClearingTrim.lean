module
public import ClearingFixed

@[expose] public section
/-! ## Outward rounding in the eight-site linear contraction

The coordinates represented by integer bounds are real numbers.
Division of a lower bound therefore rounds toward negative infinity.
Upper bounds use the opposite direction.
-/
namespace ElevenPilot.Clearing.Fast
open Real Twelve Short
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

def lower (l n d : ℤ) :=
  let q := n/d
  if 0<d ∧ q*d ≤ n then max l q else l

def upper (h n d : ℤ) := -lower (-h) (-n) d

theorem lower_ok {l n d : ℤ} {x : ℝ} (a : l≤x) (p : (n:ℝ) ≤ d*x) :
    (lower l n d : ℝ) ≤ x := by
  unfold lower
  dsimp only
  split
  · rename_i g
    have hd : (0:ℝ) < d := Int.cast_pos.mpr g.1
    have t := Int.cast_le (R:=ℝ) |>.mpr g.2
    rw [Int.cast_mul] at t
    rw [Int.cast_max]
    refine max_le a ((mul_le_mul_iff_left₀ hd).mp ?_)
    simpa only [mul_comm x] using t.trans p
  exact a

theorem upper_ok {h n d : ℤ} {x : ℝ} (a : x≤h) (p : (d:ℝ)*x ≤ n) :
    x ≤ (upper h n d : ℝ) := by
  have t := lower_ok (l:= -h) (n:= -n) (d:=d) (x:= -x)
    (by rw [Int.cast_neg];exact neg_le_neg a)
    (by rw [Int.cast_neg,mul_neg];exact neg_le_neg p)
  rw [upper,Int.cast_neg]
  linarith only [t]

structure Line where
  slope : ℤ
  left : ℤ
  right : ℤ

def line (i : Index) : Line :=
  match i.val with
  | 0 => ⟨171124079,85562041,-85562038⟩
  | 1 => ⟨75049158,207694183,-195476874⟩
  | 2 => ⟨75049158,132645026,-120427716⟩
  | 3 => ⟨75049158,55850539,-47123887⟩
  | 4 => ⟨78539816,-13962632,22689283⟩
  | 5 => ⟨80285146,-90757119,101229099⟩
  | 6 => ⟨83775804,-175930550,180709757⟩
  | _ => ⟨0,0,0⟩

def index (i : Index) := if i=0 then 0 else 2*i.val+2
def along (i : Index) (a b : ℤ) : Weight :=
  if i=0 then ⟨a,0,b⟩ else ⟨0,a,b⟩
def coordinate (i : Index) (q : Square) := if i=0 then localX q else localY q

private theorem labels (i : Index) (hi : i≠7) :
    fixed (index i) = Row.item i (along i (line i).slope 100000000) ((line i).left*1000000) ∧
    fixed (index i+1) = Row.item i (along i (-(line i).slope) (-100000000))
      ((line i).right*1000000) ∧ 0 ≤ (line i).slope := by
  fin_cases i <;> first | exact ⟨rfl,rfl,by decide⟩ | exact (hi rfl).elim

private theorem along_value (i : Index) (q : Square) (z : ℝ) (a b : ℤ) :
    (along i a b).value q z = a*coordinate i q+b*rot q z := by
  by_cases h : i=0 <;> simp [along,coordinate,h,Weight.value]

structure Line.Holds (L : Line) (x t : ℝ) : Prop where
  nonneg : (0:ℝ) ≤ L.slope
  low : 0 ≤ (L.left:ℝ)*1000000+L.slope*x+100000000*t
  high : 0 ≤ (L.right:ℝ)*1000000-L.slope*x-100000000*t

theorem line_ok {F : Sites} (h : Outside F) (i : Index) (hi : i≠7) :
    (line i).Holds (coordinate i (F i)) (rot (F i) (origin F)) := by
  obtain ⟨p,q,k⟩ := labels i hi
  have a := fixed_holds h (index i)
  have b := fixed_holds h (index i+1)
  rw [p,Row.Holds,Row.item_value,along_value] at a
  rw [q,Row.Holds,Row.item_value,along_value] at b
  push_cast at a b
  exact ⟨Int.cast_nonneg k, by linarith only [a], by linarith only [b]⟩

structure Band where
  l : ℤ
  r : ℤ
  t : ℤ
  T : ℤ

structure Band.Holds (B : Band) (x t : ℝ) : Prop where
  lo : B.l ≤ x
  hi : x ≤ B.r
  tlo : B.t ≤ t
  thi : t ≤ B.T

def trim (L : Line) (B : Band) : Band :=
  let t := lower B.t (-L.left*1000000 - L.slope*B.r) 100000000
  let T := upper B.T (L.right*1000000 - L.slope*B.l) 100000000
  ⟨lower B.l (-L.left*1000000 - 100000000*T) L.slope,
   upper B.r (L.right*1000000 - 100000000*t) L.slope,t,T⟩

theorem trim_ok {L : Line} {B : Band} {x t : ℝ} (p : L.Holds x t) (h : B.Holds x t) :
    (trim L B).Holds x t := by
  have l : (lower B.t (-L.left*1000000 - L.slope*B.r) 100000000:ℝ) ≤ t := by
    apply lower_ok h.tlo
    push_cast
    linarith only [p.low,mul_le_mul_of_nonneg_left h.hi p.nonneg]
  have r : t ≤ (upper B.T (L.right*1000000 - L.slope*B.l) 100000000:ℝ) := by
    apply upper_ok h.thi
    push_cast
    linarith only [p.high,mul_le_mul_of_nonneg_left h.lo p.nonneg]
  simp only [trim]
  refine ⟨lower_ok h.lo ?_, upper_ok h.hi ?_,l,r⟩
  · push_cast
    linarith only [p.low,r]
  · push_cast
    linarith only [p.high,l]

def push (i : Index) (b : Bin) : Bin :=
  if i=0 then
    let v := trim (line i) ⟨b.x,b.X,b.t,b.T⟩
    ⟨v.l,b.y,v.t,v.r,b.Y,v.T⟩
  else
    let v := trim (line i) ⟨b.y,b.Y,b.t,b.T⟩
    ⟨b.x,v.l,v.t,b.X,v.r,v.T⟩

theorem push_ok {F : Sites} (h : Outside F) (i : Index) (hi : i≠7)
    {b : Bin} (p : b.Contains (F i) (origin F)) : (push i b).Contains (F i) (origin F) := by
  have k := line_ok h i hi
  by_cases h₀ : i=0
  · subst i
    have z := trim_ok (B:=⟨b.x,b.X,b.t,b.T⟩) k ⟨p.x,p.X,p.t,p.T⟩
    exact ⟨z.lo,p.y,z.tlo,z.hi,p.Y,z.thi⟩
  simp only [coordinate,ite_eq_right h₀] at k
  have z := trim_ok (B:=⟨b.y,b.Y,b.t,b.T⟩) k ⟨p.y,p.Y,p.t,p.T⟩
  rw [push,ite_eq_right h₀]
  exact ⟨p.x,z.lo,z.tlo,p.X,z.hi,z.thi⟩

end
end ElevenPilot.Clearing.Fast
