module
public import ClearingEdge
public import ClearingFixed
public import ClearingChords
public import RimNear
@[expose] public section

/-! ## A dual bound on a fixed box

A proof consists of nonnegative multiples of the common inequalities
and a list of independently certified pair bounds. The angle of the
first site is the common clock minus its linear adjustment. -/
namespace ElevenPilot.Clearing
open Real Twelve Short Pressure
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

structure Input (F : Sites) : Prop where
  outer : Outside F
  cost : Prices F
  improvement : Close F → Low F (133/100)

def narrowEnough (B : Domain) : Bool :=
  decide (450000 ≤ (B 0).x ∧ (B 0).X ≤ 500000 ∧ (B 0).Y ≤ -520000 ∧
    (B 6).X ≤ 1550000 ∧ 360000 ≤ (B 6).y ∧ -10000 ≤ (B 7).y ∧ (B 7).Y ≤ 80000 ∧
    -541052 ≤ (B 7).t ∧ (B 7).T ≤ -471239 ∧
    (B 6).T-(B 0).t ≤ 3191592 ∧ 3121593 ≤ (B 6).t-(B 0).T)

def improvementRow : Row :=
  .pair 0 6 ⟨133000000,0,100000000⟩ ⟨133000000,0,-100000000⟩ 48159266000000

variable {F : Sites} {B : Domain} {P : Atlas}

theorem improvement_holds (h : Input F) (p : Located B F)
    (e : narrowEnough B=true) : improvementRow.Holds F := by
  obtain ⟨a,b,c,d,f,g,i,k,l,m,n⟩ := of_decide_eq_true e
  have r : Close F := by
    have A := p 0
    have C := p 6
    have D := p 7
    obtain ⟨a₁,_,c₁,a₂,b₂,c₂⟩ := A
    obtain ⟨_,d₁,e₁,d₂,_,e₂⟩ := C
    obtain ⟨_,f₁,g₁,_,f₂,g₂⟩ := D
    unfold localX at a₁ a₂ d₂
    unfold localY at b₂ d₁ f₁ f₂
    unfold rot at c₁ c₂ e₁ e₂ g₁ g₂
    constructor
    · linarith only [a₁,show (450000:ℝ) ≤ (B 0).x by exact_mod_cast a]
    · linarith only [a₂,show ((B 0).X:ℝ) ≤ 500000 by exact_mod_cast b]
    · linarith only [b₂,show ((B 0).Y:ℝ) ≤ -520000 by exact_mod_cast c]
    · linarith only [d₂,show ((B 6).X:ℝ) ≤ 1550000 by exact_mod_cast d]
    · linarith only [d₁,show (360000:ℝ) ≤ (B 6).y by exact_mod_cast f]
    · linarith only [f₁,show (-10000:ℝ) ≤ (B 7).y by exact_mod_cast g]
    · linarith only [f₂,show ((B 7).Y:ℝ) ≤ 80000 by exact_mod_cast i]
    · norm_num [tick,turnUnit]
      linarith only [g₁,pi_gt_d20,show (-541052:ℝ) ≤ (B 7).t by exact_mod_cast k]
    · norm_num [tick,turnUnit]
      linarith only [g₂,pi_lt_d20,show ((B 7).T:ℝ) ≤ -471239 by exact_mod_cast l]
    · linarith only [c₁,e₂,pi_gt_d20,show ((B 6).T:ℝ)-(B 0).t ≤ 3191592 by exact_mod_cast m]
    · linarith only [c₂,e₁,pi_lt_d20,show (3121593:ℝ) ≤ ((B 6).t:ℝ)-(B 0).T by exact_mod_cast n]
  have a' := h.improvement r
  unfold Low at a'
  simp only [improvementRow,Row.Holds,Row.pair_value,Weight.value,localX,rot]
  push_cast
  linarith only [a',pi_lt_d20]

abbrev Discounts := Fin 4 → Discount
def globalRow (A : Discounts) (k : ℕ) :=
  if k < 16 then fixed k else if k=16 then improvementRow else
    let j := (k-17)%4
    (A ⟨j,Nat.mod_lt _ (by decide)⟩).row j
def globalCheck (A : Discounts) (B : Domain) (k : ℕ) : Bool :=
  if k < 16 then true else if k=16 then narrowEnough B else
    let j := (k-17)%4
    (A ⟨j,Nat.mod_lt _ (by decide)⟩).valid j B

theorem global_sound (h : Input F) (p : Located B F) (A : Discounts) (k : ℕ)
    (ok : globalCheck A B k=true) : (globalRow A k).Holds F := by
  unfold globalCheck at ok
  unfold globalRow
  split
  · exact fixed_holds h.outer k
  · next neg =>
    rw [ite_eq_right neg] at ok
    split
    · next eq =>
      rw [ite_eq_left eq] at ok
      exact improvement_holds h p ok
    · next neq =>
      rw [ite_eq_right neq] at ok
      exact Discount.sound h.cost p ok

def variableSum (A : Discounts) : List ℕ → Row
  | [] => .zero
  | k::l => ((globalRow A (k &&& 31)).times (k >>> 5)).plus (variableSum A l)

theorem variableSum_sound (h : Input F) (p : Located B F) (A : Discounts)
    (L : List ℕ) (ok : L.all (fun k => globalCheck A B (k &&& 31)) = true) :
    (variableSum A L).Holds F := by
  induction L with
  | nil => simp [variableSum,Row.Holds]
  | cons k l ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact ((global_sound h p A _ ok.1).times (Int.natCast_nonneg _)).plus (ih ok.2)

structure Dual where
  rows : List ℕ
  tests : List ℕ

def Dual.row (u : Dual) (A : Discounts) : Row :=
  (variableSum A u.rows).plus ((bids u.tests).times 100000000)

def Dual.check (u : Dual) (A : Discounts) (P : Atlas) : Bool :=
  u.rows.all (fun k => globalCheck A (fun i => (P i).bin) (k &&& 31)) &&
    u.tests.all (fun k => (ticket k).accept P)

theorem Dual.sound (h : Input F) (p : Covered P F) {u : Dual} {A : Discounts}
    (ok : u.check A P=true) : (u.row A).Holds F := by
  rw [check,Bool.and_eq_true] at ok
  have pl : Located (fun i => (P i).bin) F := fun i => (p i).bounds
  exact (variableSum_sound h pl A u.rows ok.1).plus
    ((bids_sound h.outer p _ ok.2).times (by decide))

end
end ElevenPilot.Clearing
