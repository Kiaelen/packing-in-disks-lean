module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section

/-!
# Eleven squares in a disk

The disk is centered at zero. Each square has its own frame (u,v), (-v,u)
and center coordinates a,b in that frame. Arbitrary real orientations are
allowed. Closed squares must be contained and open interiors must be
pairwise disjoint. In the final two statements the sides may vary.

The equations below specify the number and the model configurations.
They impose no extra contact conditions on a competing packing.
-/
namespace SquareGrid
noncomputable section
open Real

abbrev Point := ℝ × ℝ

structure Pose where
  u : ℝ
  v : ℝ
  a : ℝ
  b : ℝ

def valid (p : Pose) : Prop := p.u^2 + p.v^2 = 1
def X (p : Pose) (z : Point) : ℝ := p.u*z.1+p.v*z.2
def Y (p : Pose) (z : Point) : ℝ := p.u*z.2-p.v*z.1
def world (p : Pose) (x y : ℝ) : Point := (p.u*x-p.v*y, p.v*x+p.u*y)

def closed (p : Pose) (s : ℝ) (z : Point) : Prop :=
  |X p z - p.a| ≤ s/2 ∧ |Y p z - p.b| ≤ s/2

def inside (p : Pose) (s : ℝ) (z : Point) : Prop :=
  |X p z - p.a| < s/2 ∧ |Y p z - p.b| < s/2

def apart (p q : Pose) (s : ℝ) : Prop :=
  ∀ z, inside p s z → ¬ inside q s z

def Packing {n : ℕ} (f : Fin n → Pose) (s r : ℝ) : Prop :=
  0 ≤ r ∧ (∀ i, valid (f i)) ∧
  (∀ i z, closed (f i) s z → z.1^2 + z.2^2 ≤ r^2) ∧
  (∀ i j, i ≠ j → apart (f i) (f j) s)

def UnitFeasible (n : ℕ) (r : ℝ) : Prop := ∃ f : Fin n → Pose, Packing f 1 r

/-- The infimum is taken over all poses, without a grid restriction. -/
def radius (n : ℕ) : ℝ := sInf {r | UnitFeasible n r}

end
end SquareGrid

namespace Quadratic
abbrev Vec (n : ℕ) := Fin n → ℝ
end Quadratic

namespace ElevenRoot
open Quadratic Real SquareGrid
noncomputable section

def scale : ℤ := 100000000000000000000000000000000000000000000000000000000000000000

def seed : Fin 26 → ℤ :=
  ![147622946170075369256706161326440693194526054785721742751688123612, -49785947262833252638447281700699055426816075670706326370608180547, 47622946170075369256706161326440693194526054785721742751688123612, -54018419421899348663709442636370692141465893931944076904997046503, 147406199897758550904043119492215508958811620585548305287621958511, 50214052737166747361552718299300944573183924329293673629391819453, -146217711594503787849398905643760607980505808848561003056083949506, 77883176404934472535516602557920268436550181088309312704081787946, 65322465883694443582440241227585013552126348504490393944603626005, 152244486933777686397037203939226408798251688850758842354206432428, -64043332657254511253527791620699078951007942114814436500558560233, -139752950966534991749529005484256274790762734360101477765586176904, -52377053829924630743293838673559306805473945214278257248311876388, 22864040713915392945567609932743930081570270410833108303236757173, 61645694022496812521067878244276831819572223174243099494001570925, 35956667342745488746472208379300921048992057885185563499441439767, -154018419421899348663709442636370692141465893931944076904997046503, -152377053829924630743293838673559306805473945214278257248311876388, -39752950966534991749529005484256274790762734360101477765586176904, -52567840369509104155491293605718743477548197793834439955642258833, 141301665390907090450028488571112871689102605885832392937802774409, 88260246120893865715518556065767509799182367596923711314560666203, -47012008622045062854572660018585576655443463299897869624775263498, 91898141071915945301872815018453424731478546385141181473375643699, -39430085816876377067681826742841623190597687827233171324621591157, 221386684613328644884004288687450535003467506728183237115361521266]

/-! Coordinates 0 to 20 are the eleven center pairs, omitting the height
of the seventh. The two oriented frames are given by coordinates 21 to 24.
The radius is coordinate 25. Signs of corner and edge contacts follow
the order in the eleven-square paper. -/
structure Contacts (t : Vec 26) : Prop where
  wall1 : (2*t 25)^2 - (2*(t 0) + 1)^2 - (2*(t 1) - 1)^2 = 0
  wall2 : (2*t 25)^2 - (2*(t 4) + 1)^2 - (2*(t 5) + 1)^2 = 0
  wall3 : (2*t 25)^2 - (2*(t 6) + (-(t 21) + (t 22)))^2 - (2*(t 7) + (-(t 22) - (t 21)))^2 = 0
  wall4 : (2*t 25)^2 - (2*(t 6) + (-(t 21) - (t 22)))^2 - (2*(t 7) + (-(t 22) + (t 21)))^2 = 0
  wall5 : (2*t 25)^2 - (2*(t 8) + (-(t 23) - (t 24)))^2 - (2*(t 9) + (-(t 24) + (t 23)))^2 = 0
  wall6 : (2*t 25)^2 - (2*(t 8) + ((t 23) - (t 24)))^2 - (2*(t 9) + ((t 24) + (t 23)))^2 = 0
  wall7 : (2*t 25)^2 - (2*(t 10) - 1)^2 - (2*(t 11) - 1)^2 = 0
  wall8 : (2*t 25)^2 - (2*(t 15) + 1)^2 - (2*(t 16) - 1)^2 = 0
  wall9 : (2*t 25)^2 - (2*(t 17) - 1)^2 - (2*(t 18) - 1)^2 = 0
  wall10 : (2*t 25)^2 - (2*(t 19) + (-(t 21) - (t 22)))^2 - (2*(t 20) + (-(t 22) + (t 21)))^2 = 0
  parallel1 : ((t 0) - (t 2)) - 1 = 0
  parallel2 : -((t 1) - (t 5)) - 1 = 0
  parallel3 : ((t 2) - (t 12)) - 1 = 0
  parallel4 : (-(t 24)*((t 8) - (t 13)) + (t 23)*((t 9) - (t 14))) - 1 = 0
  parallel5 : ((t 3) - (t 16)) - 1 = 0
  parallel6 : -((t 10) - (t 15)) - 1 = 0
  parallel7 : -((t 11) - (t 18)) - 1 = 0
  parallel8 : ((t 12) - (t 17)) - 1 = 0
  parallel9 : ((t 22)*((t 6) - (t 19)) - (t 21)*((t 7) - (t 20))) - 1 = 0
  tilted1 : ((t 23)*(2*((t 4) - (t 8)) - 1) + (t 24)*(2*((t 5) - (t 9)) + 1)) - 1 = 0
  tilted2 : (2*((t 14) - (t 3)) + ((t 24) - (t 23))) - 1 = 0
  tilted3 : (2*((t 7) - (t 18)) + ((t 22) - (t 21))) - 1 = 0
  tilted4 : (-(t 23)*(2*((t 19) - (t 8)) + ((t 21) - (t 22))) - (t 24)*(2*((t 20) - (t 9)) + ((t 22) + (t 21)))) - 1 = 0
  tilted5 : ((t 21)*(2*((t 13) - (t 19)) + (-(t 23) - (t 24))) + (t 22)*(2*((t 14) - (t 20)) + (-(t 24) + (t 23)))) - 1 = 0
  unitA : (t 21)^2 + (t 22)^2 - 1 = 0
  unitB : (t 23)^2 + (t 24)^2 - 1 = 0

def Enclosed (t : Vec 26) : Prop := ∀ i, |scale*t i-seed i| ≤ 1

structure Tile where
  x : ℝ
  y : ℝ
  u : ℝ
  v : ℝ

def Tile.pose (p : Tile) : Pose :=
  ⟨p.u,p.v,p.u*p.x+p.v*p.y,p.u*p.y-p.v*p.x⟩

def board (t : Vec 26) (h : ℝ) : Fin 11 → Tile :=
  ![⟨t 0,t 1,1,0⟩,
    ⟨t 2,t 3,1,0⟩,
    ⟨t 4,t 5,1,0⟩,
    ⟨t 6,t 7,t 21,t 22⟩,
    ⟨t 8,t 9,t 23,t 24⟩,
    ⟨t 10,t 11,1,0⟩,
    ⟨t 12,h,1,0⟩,
    ⟨t 13,t 14,t 23,t 24⟩,
    ⟨t 15,t 16,1,0⟩,
    ⟨t 17,t 18,1,0⟩,
    ⟨t 19,t 20,t 21,t 22⟩]

def bottom (t : Vec 26) : ℝ := t 11+1

def top (t : Vec 26) : ℝ :=
  t 14 + ((-t 24)*(t 13-t 12) - (1-t 24+t 23)/2) / t 23

def Moving (t : Vec 26) (h : ℝ) : Prop := bottom t ≤ h ∧ h ≤ top t

def layout (t : Vec 26) (h : ℝ) : Fin 11 → Pose := fun i => (board t h i).pose

def flipPoint (b : Bool) (z : Point) : Point := if b then (z.1,-z.2) else z

def place (α : ℝ) (b : Bool) (z : Point) : Point :=
  flipPoint b (cos α*z.1 - sin α*z.2, sin α*z.1 + cos α*z.2)

def Congruent (f g : Fin 11 → Pose) : Prop :=
  ∃ α : ℝ, ∃ b : Bool, ∃ σ : Equiv.Perm (Fin 11),
  ∀ i z, inside (f (σ i)) 1 (place α b z) ↔ inside (g i) 1 z

def InFamily (t : Vec 26) (f : Fin 11 → Pose) : Prop :=
  (∀ i, valid (f i)) ∧ ∃ h, bottom t ≤ h ∧ h ≤ top t ∧ Congruent f (layout t h)

def Varied (f : Fin 11 → Pose) (d : Fin 11 → ℝ) (r : ℝ) : Prop :=
  0 ≤ r ∧ (∀ i, 0 < d i) ∧ (∀ i, valid (f i)) ∧
  (∀ i z, closed (f i) (d i) z → z.1^2 + z.2^2 ≤ r^2) ∧
  ∀ i j, i ≠ j → ∀ z, inside (f i) (d i) z → ¬inside (f j) (d j) z

def dilate (a : ℝ) (p : Pose) : Pose := ⟨p.u,p.v,a*p.a,a*p.b⟩

/-- Compare the other ten tiles to the model in the frame of tile seven.
The latter has its own height, which may lie slightly beyond the optimal
interval. The comparison angles are in radians. -/
def CloseTo (t : Vec 26) (r : ℝ) (f : Fin 11 → Pose) : Prop :=
  let D := (r^2-(t 25)^2)/(2*t 25)
  ∃ B : Fin 11 → Tile, Congruent f (Tile.pose ∘ B) ∧
    Packing (Tile.pose ∘ B) 1 r ∧ (B 6).u = 1 ∧ (B 6).v = 0 ∧
    (∀ i, let p := board t (B 6).y i
          |(B i).x-p.x| ≤ 201*D ∧ |(B i).y-p.y| ≤ 201*D ∧
          ∃ α : ℝ, |α| ≤ 201*D ∧
            p.u*(B i).u+p.v*(B i).v = cos α ∧ p.u*(B i).v-p.v*(B i).u = sin α) ∧
    bottom t - 402*D ≤ (B 6).y ∧ (B 6).y ≤ top t + 402*D

end
end ElevenRoot

namespace ElevenDisk
open Real SquareGrid Quadratic ElevenRoot
noncomputable section

/-- The indicated box isolates exactly one solution of the contact equations. -/
theorem isolated : ∃! t : Vec 26, Enclosed t ∧ Contacts t := by
  sorry

/-- The minimum is attained. The two strict bounds differ by 10⁻⁶⁰. -/
theorem minimum :
    IsLeast {r : ℝ | UnitFeasible 11 r} (radius 11) ∧
    2.213866846133286448840042886874505350034675067281832371153615 < radius 11 ∧
    radius 11 < 2.213866846133286448840042886874505350034675067281832371153616 := by
  sorry

/-- An exact specification by polynomial equalities and a rational box. -/
theorem exact_radius (r : ℝ) :
    IsLeast {s : ℝ | UnitFeasible 11 s} r ↔
      ∃ t : Vec 26, Enclosed t ∧ Contacts t ∧ t 25 = r := by
  sorry

/-- Complete classification with arbitrary frames and labels. -/
theorem classification (f : Fin 11 → Pose) :
    Packing f 1 (radius 11) ↔ ∃ t : Vec 26, Enclosed t ∧ Contacts t ∧ InFamily t f := by
  sorry

/-- Both endpoints are attained. The height of site seven ranges over
a nondegenerate closed interval when the other ten sites are fixed. -/
theorem slider (t : Vec 26) (he : Enclosed t) (hc : Contacts t) :
    bottom t < top t ∧
    ∀ h : ℝ, Packing (layout t h) 1 (radius 11) ↔ bottom t ≤ h ∧ h ≤ top t := by
  sorry

/-- The free parameter labels inequivalent packing orbits. -/
theorem distinct (t : Vec 26) (he : Enclosed t) (hc : Contacts t) (h k : ℝ)
    (hh : Moving t h) (hk : Moving t k)
    (hs : Congruent (layout t h) (layout t k)) : h = k := by
  sorry

/-- Uniform stability on a specified closed interval of disk radii. -/
theorem stability (f : Fin 11 → Pose) (r : ℝ) (hp : Packing f 1 r)
    (hr : radius 11 ≤ r) (hu : r ≤ 2.21386685) :
    ∃ t : Vec 26, Enclosed t ∧ Contacts t ∧ t 25 = radius 11 ∧ CloseTo t r f := by
  sorry

/-- The full half-open range on which exactly eleven unit squares fit. -/
theorem capacity (r : ℝ) :
    IsGreatest {n : ℕ | UnitFeasible n r} 11 ↔ radius 11 ≤ r ∧ r < √5 := by
  sorry

/-- The largest possible minimum side when lengths vary independently. -/
theorem largest_minimum :
    IsGreatest {s : ℝ | ∃ f d, Varied f d 1 ∧ s = ⨅ i, d i} (1/radius 11) := by
  sorry

/-- Even the movable square cannot be enlarged at equality. -/
theorem equality (f : Fin 11 → Pose) (d : Fin 11 → ℝ) :
    (Varied f d 1 ∧ (⨅ i, d i) = 1/radius 11) ↔
      (∀ i, d i = 1/radius 11) ∧
      ∃ t : Vec 26, Enclosed t ∧ Contacts t ∧ InFamily t (dilate (radius 11) ∘ f) := by
  sorry

end
end ElevenDisk
