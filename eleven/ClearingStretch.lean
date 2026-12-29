module
public import ClearingWider
@[expose] public section

/-! ## Paying for the short band when the final coordinate drops -/
namespace ElevenPilot.Clearing
open Real Twelve Short Pressure Pressure.Rim StarterPanel
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192

structure Intermediate (F : Sites) : Prop where
  tx : 44/100 ≤ (F 0).a
  tX : (F 0).a ≤ 54/100
  ty : (F 0).b ≤ -40/100
  gX : (F 6).a ≤ 157/100
  gy : 22/100 ≤ (F 6).b
  uy : -4/100 ≤ (F 7).b
  uY : (F 7).b ≤ 15/100
  low : -564/1000 ≤ (F 7).θ - origin F
  high : (F 7).θ - origin F ≤ -39/100
  p : -88/1000 ≤ π+(F 0).θ-(F 6).θ
  P : π+(F 0).θ-(F 6).θ ≤ 2/100

variable {F : Sites} {q : Square}
theorem Carrier.stretch (v : Carrier q F) (p : Outside F) (h : Intermediate F) :
    Low F (8/5) := by
  let e := π+(F 0).θ-q.θ
  let d := q.θ-(F 6).θ
  have eq : e+d=π+(F 0).θ-(F 6).θ := by unfold e d; ring
  have hp : -88/1000 ≤ e+d := h.p.trans eq.ge
  have hP : e+d ≤ 2/100 := eq.le.trans h.P
  have n := v.nearEnd p
  have cap : 4*(1+q.a-(F 6).a) ≤ d := n.strong v.gq
  have used : 0 ≤ e+rate*(q.a+(F 0).a-1) := v.ends.free
  have due : 0 ≤ e+11/2*(q.a+(F 0).a-1) := v.ends.due
  have free : 99/100 ≤ q.a+(F 0).a := v.ends.short.1
  have hu : e ≤ 7/100 := v.ends.short.2.1
  unfold Low
  rw [←eq]
  rcases le_total e (-10/100) with large|small
  · have r : 0 ≤ q.a+(F 0).a-1 := by linarith only [due,large]
    linarith only [hp,cap,large,used,mul_le_mul_of_nonneg_right rate_bounds.2 r]
  have x : 45/100 ≤ q.a := by linarith only [free,h.tX]
  have X : q.a ≤ 60/100 := by linarith only [cap,h.gX,hP,small]
  have hl := h.low
  have hh := h.high
  unfold origin at hl hh
  have h₁ := mul_le_mul_of_nonneg_left (add_le_add_left h.tx (1/2)) rate_pos.le
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add_left h.tX (1/2)) rate_pos.le
  have ea : e=π+(F 0).θ-q.θ := rfl
  have a : 0 ≤ q.θ-(F 7).θ-π/2 ∧ q.θ-(F 7).θ-π/2 ≤ 63/100 := by
    constructor <;> linarith only [hh,hl,ea,hu,h₁,h₂,pi_gt_d20,pi_lt_d20,
      small,rate_bounds.1,rate_bounds.2]
  have ht := Wider.offset a.1 a.2 x X (by linarith only [v.ends.start.y])
    p.u h.uy h.uY v.qu (by ring)
  have base : 8/5*(1-q.a-(F 0).a) ≤ e := by
    rcases le_total e 0 with z|z
    · have r := Wider.anchors v.qt v.ends.start p.t x ht h.tx h.ty rfl small z
      linarith only [r,z]
    · linarith only [due,z]
  rcases le_total 0 d with z|z
  · linarith only [base,cap,z]
  have k := Wider.radial n v.gq (by linarith only [cap,h.gX,z]) ht h.gy
    (show d=q.θ-(F 6).θ by rfl) (by linarith only [hp,hu]) z
  linarith only [base,k,z]

def middleEnough (B : Domain) : Bool :=
  decide (440000 ≤ (B 0).x ∧ (B 0).X ≤ 540000 ∧ (B 0).Y ≤ -400000 ∧
    (B 6).X ≤ 1570000 ∧ 220000 ≤ (B 6).y ∧ -40000 ≤ (B 7).y ∧ (B 7).Y ≤ 150000 ∧
    -564000 ≤ (B 7).t ∧ (B 7).T ≤ -390000 ∧
    (B 6).T-(B 0).t ≤ 3229592 ∧ 3121593 ≤ (B 6).t-(B 0).T)

def middleRow : Row :=
  .pair 0 6 ⟨160000000,0,100000000⟩ ⟨160000000,0,-100000000⟩ (-5840734000000)

variable {F : Sites} {B : Domain} {P : Atlas}

theorem middle_holds (h : Intermediate F → Low F (8/5)) (p : Located B F)
    (e : middleEnough B=true) : middleRow.Holds F := by
  obtain ⟨a,b,c,d,f,g,i,k,l,m,n⟩ := of_decide_eq_true e
  have r : Intermediate F := by
    have A := p 0
    have C := p 6
    have D := p 7
    obtain ⟨a₁,_,c₁,a₂,b₂,c₂⟩ := A
    obtain ⟨_,d₁,e₁,d₂,_,e₂⟩ := C
    obtain ⟨_,f₁,g₁,_,f₂,g₂⟩ := D
    unfold localX at a₁ a₂ d₂
    unfold localY at b₂ d₁ f₁ f₂
    unfold rot at c₁ c₂ e₁ e₂ g₁ g₂
    replace a := Int.cast_le (R:=ℝ) |>.mpr a
    replace b := Int.cast_le (R:=ℝ) |>.mpr b
    replace c := Int.cast_le (R:=ℝ) |>.mpr c
    replace d := Int.cast_le (R:=ℝ) |>.mpr d
    replace f := Int.cast_le (R:=ℝ) |>.mpr f
    replace g := Int.cast_le (R:=ℝ) |>.mpr g
    replace i := Int.cast_le (R:=ℝ) |>.mpr i
    replace k := Int.cast_le (R:=ℝ) |>.mpr k
    replace l := Int.cast_le (R:=ℝ) |>.mpr l
    replace m := Int.cast_le (R:=ℝ) |>.mpr m
    replace n := Int.cast_le (R:=ℝ) |>.mpr n
    push_cast at a b c d f g i k l m n
    constructor <;> linarith only [a₁,a₂,b₂,c₁,c₂,d₂,d₁,e₁,e₂,f₁,f₂,g₁,g₂,
      a,b,c,d,f,g,i,k,l,m,n,pi_lt_d20,pi_gt_d20]
  have a' := h r
  unfold Low at a'
  simp only [middleRow,Row.Holds,Row.pair_value,Weight.value,localX,rot]
  push_cast
  linarith only [a',pi_lt_d20]

end
end ElevenPilot.Clearing
