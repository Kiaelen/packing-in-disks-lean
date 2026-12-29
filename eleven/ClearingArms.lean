module
public import ClearingBatch
public import ClearingFast
@[expose] public section

/-!
## A telescoping price along three successive interfaces

Each intermediate site has a list of strips, with an affine price
chosen separately on each strip. An incoming and outgoing inequality
use the same strip at their common site. Thus the two intermediate
terms cancel even at an endpoint shared by two strips.
-/
namespace ElevenPilot.Clearing.Arm
open Real Twelve Short
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

structure Stop where
  panel : Panel
  price : Price
  splitAt : ℤ

def Stop.val (p : Stop) (q : Square) := q.θ + p.price.rate q

def shrink (i : Index) (b : Bin) :=
  Fast.contract i (Fast.contract i b)

def Stop.test (i : Index) (c : Bin) (p : Stop) : Bool :=
  let b := Fast.contract i (shrink i c)
  Fast.covers p.panel.bin b && p.panel.valid (radiusFloor i) (facets i)

def checkStops (i : Index) (b : Bin) : List Stop → Bool
  | [] => false
  | p::l =>
    if l.isEmpty then p.test i b else
      p.test i {b with Y:=p.splitAt} &&
      checkStops i {b with y:=p.splitAt} l

variable {F : Sites} {z : ℝ} {B : Domain} {i j : Index} {b : Bin}
    {p q : Stop} {P Q : List Stop}

theorem shrink_ok (h : Outside F) (i : Index) {b : Bin}
    (v : b.Contains (F i) (origin F)) : (shrink i b).Contains (F i) (origin F) :=
  Fast.contract_ok h i (Fast.contract_ok h i v)

theorem Stop.sound (h : Outside F) (v : b.Contains (F i) (origin F))
    (ok : p.test i b=true) : p.panel.Covers (F i) (origin F) := by
  rw [test,Bool.and_eq_true] at ok
  exact Panel.sound (h.ground i) (h.size i)
    (Fast.covers_ok (Fast.contract_ok h i (shrink_ok h i v)) ok.1) ok.2

theorem getStop (h : Outside F) (v : b.Contains (F i) (origin F))
    (ok : checkStops i b P=true) :
    ∃ p ∈ P, p.panel.Covers (F i) (origin F) := by
  induction P generalizing b with
  | nil => simp [checkStops] at ok
  | cons p l ih =>
    rw [checkStops] at ok
    split at ok
    · exact ⟨p,List.mem_cons_self,Stop.sound h v ok⟩
    rw [Bool.and_eq_true] at ok
    rcases le_total (localY (F i)) p.splitAt with a|a
    · exact ⟨p,List.mem_cons_self,Stop.sound (b:={b with Y:=p.splitAt}) h ⟨v.x,v.y,v.t,v.X,a,v.T⟩ ok.1⟩
    obtain ⟨q,hq,hc⟩ := ih (b:={b with y:=p.splitAt}) ⟨v.x,a,v.t,v.X,v.Y,v.T⟩ ok.2
    exact ⟨q,List.mem_cons_of_mem _ hq,hc⟩

structure Transfer where
  lo : ℤ
  hi : ℤ
  word : ℕ

def test (gap : ℤ) (p q : Stop) (v : Transfer) : Bool :=
  p.panel.interval q.panel gap v.lo v.hi &&
    (decide (v.hi ≤ v.lo) ||
      pass ⟨p.panel.shape,p.price⟩ ⟨q.panel.shape,q.price.inv⟩
        0 100000000 v.lo v.hi v.word)

theorem send {t u : Square} {d : ℤ} {v : Transfer} (h : Link t u d)
    (a : p.panel.Covers t z) (b : q.panel.Covers u z)
    (ok : test d p q v=true) : p.val t ≤ q.val u := by
  simp only [test,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  obtain ⟨l,r⟩ := Panel.interval_sound a b h ok.1
  rcases ok.2 with e|e
  · exact (not_lt.mpr ((degrees_mono e).trans l) r).elim
  have c := pass_sound (P:=⟨_,p.price⟩) (Q:=⟨_,q.price.inv⟩)
    a.points b.points b.size a.size h.sep l r e
  norm_num [Price.rate_inv] at c
  unfold Stop.val
  linarith only [c]

def across {α β : Type} (check : α → β → Bool) : List α → List β → Bool
  | [],_ => true
  | _::_,[] => false
  | a::l,b::r => check a b && across check l r

theorem across_ok {α β : Type} {check : α → β → Bool} {l : List α} {r : List β}
    {x : α} (hx : x ∈ l) (ok : across check l r=true) : ∃ y, check x y=true := by
  induction l generalizing r with
  | nil => simp at hx
  | cons a l ih =>
    cases r with
    | nil => simp [across] at ok
    | cons b r =>
      rw [across,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp hx with h|h
      · subst x; exact ⟨b,ok.1⟩
      exact ih h ok.2

structure Road where
  first : Stop
  one : List Stop
  two : List Stop
  last : Stop
  enter : List Transfer
  cross : List (List Transfer)

def Road.opened (r : Road) (B : Domain) (i j k u : Index) (d : ℤ) :=
  r.first.test i (shrink i (B i)) &&
  checkStops j (shrink j (B j)) r.one &&
  checkStops k (shrink k (B k)) r.two &&
  r.last.test u (shrink u (B u)) &&
  across (test d r.first) r.one r.enter &&
  across (fun a => across (test 38336 a) r.two) r.one r.cross

theorem Road.proceed {r : Road} {k u : Index} {d : ℤ}
    (h : Outside F) (b : Located B F)
    (e : Link (F i) (F j) d) (f : Link (F j) (F k) 38336)
    (ok : r.opened B i j k u d=true) :
    ∃ q ∈ r.two, q.panel.Covers (F k) (origin F) ∧ r.last.panel.Covers (F u) (origin F) ∧
      r.first.val (F i) ≤ q.val (F k) := by
  simp only [opened,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨f₀,f₁⟩,f₂⟩,f₃⟩,g₁⟩,g₂⟩ := ok
  have c₀ := Stop.sound h (shrink_ok h i (b i)) f₀
  obtain ⟨p,hp,c₁⟩ := getStop h (shrink_ok h j (b j)) f₁
  obtain ⟨q,hq,c₂⟩ := getStop h (shrink_ok h k (b k)) f₂
  have c₃ := Stop.sound h (shrink_ok h u (b u)) f₃
  obtain ⟨_,s₁⟩ := across_ok hp g₁
  obtain ⟨_,s₂⟩ := across_ok hp g₂
  obtain ⟨_,s₃⟩ := across_ok hq s₂
  exact ⟨q,hq,c₂,c₃,(send e c₀ c₁ s₁).trans (send f c₁ c₂ s₃)⟩

def line (i j : Index) (p q : Stop) : Row :=
  .pair i j ⟨-p.price.x,-p.price.y,-100000000⟩ ⟨q.price.x,q.price.y,100000000⟩
    ((q.price.c-p.price.c)*1000000)

theorem line_holds : (line i j p q).Holds F ↔ p.val (F i) ≤ q.val (F j) := by
  rw [line,Row.Holds,Row.pair_value]
  simp only [Weight.value,rot,Stop.val,Price.rate,Price.plane]
  push_cast
  constructor <;> intro a <;> linarith only [a]

def left (B : Domain) (r : Road) (L : List Transfer) :=
  r.opened B 0 1 2 3 0 && across (fun a => test 38336 a r.last) r.two L

theorem left_ok (h : Input F) (b : Located B F) {r : Road} {L : List Transfer}
    (ok : left B r L=true) : (line 0 3 r.first r.last).Holds F := by
  rw [left,Bool.and_eq_true] at ok
  obtain ⟨q,hq,c₂,c₃,s⟩ := Road.proceed h.outer b h.outer.t2 h.outer.o23 ok.1
  obtain ⟨v,hv⟩ := across_ok hq ok.2
  exact line_holds.mpr (s.trans (send h.outer.o34 c₂ c₃ hv))

end
end ElevenPilot.Clearing.Arm
