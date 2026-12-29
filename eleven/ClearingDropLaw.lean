module
public import ClearingDropped
public import ClearingStock
@[expose] public section

/-! ## Paying for the short band when the final coordinate drops -/
namespace ElevenPilot.Clearing
open Real Twelve Short Pressure Pressure.Rim StarterPanel
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192

structure Drop (F : Sites) : Prop where
  tx : 49/100 ≤ (F 0).a
  tX : (F 0).a ≤ 54/100
  ty : (F 0).b ≤ -40/100
  gX : (F 6).a ≤ 1581/1000
  gy : 23/100 ≤ (F 6).b
  uy : -4/100 ≤ (F 7).b
  uY : (F 7).b ≤ 15/100
  low : -535/1000 ≤ (F 7).θ - origin F
  high : (F 7).θ - origin F ≤ -39/100
  p : -166/1000 ≤ π+(F 0).θ-(F 6).θ
  P : π+(F 0).θ-(F 6).θ ≤ -75/1000

variable {F : Sites} {q : Square}
theorem Carrier.from_drop (v : Carrier q F) (p : Outside F) (h : Drop F) :
    Low F (164/100) := by
  let e := π+(F 0).θ-q.θ
  let d := q.θ-(F 6).θ
  have eq : e+d=π+(F 0).θ-(F 6).θ := by unfold e d; ring
  have hp : -166/1000 ≤ e+d := h.p.trans eq.ge
  have hP : e+d ≤ -75/1000 := eq.le.trans h.P
  have n := v.nearEnd p
  have cap : 4*(1+q.a-(F 6).a) ≤ d := n.strong v.gq
  have used : 0 ≤ e+rate*(q.a+(F 0).a-1) := v.ends.free
  have due : 0 ≤ e+11/2*(q.a+(F 0).a-1) := v.ends.due
  have free : 99/100 ≤ q.a+(F 0).a := v.ends.short.1
  have hu : e ≤ 7/100 := v.ends.short.2.1
  unfold Low
  rw [←eq]
  rcases le_total e (-18/100) with large|small
  · have r : 0 ≤ q.a+(F 0).a-1 := by linarith only [due,large]
    linarith only [hp,cap,large,used,mul_le_mul_of_nonneg_right rate_bounds.2 r]
  have x : 45/100 ≤ q.a := by linarith only [free,h.tX]
  have X : q.a ≤ 608/1000 := by linarith only [cap,h.gX,hP,small]
  have hl := h.low
  have hh := h.high
  unfold origin at hl hh
  have h₁ := mul_le_mul_of_nonneg_left (add_le_add_left h.tx (1/2)) rate_pos.le
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add_left h.tX (1/2)) rate_pos.le
  have ea : e=π+(F 0).θ-q.θ := rfl
  have a : 0 ≤ q.θ-(F 7).θ-π/2 ∧ q.θ-(F 7).θ-π/2 ≤ 595/1000 := by
    constructor <;> linarith only [hh,hl,ea,hu,h₁,h₂,pi_gt_d20,pi_lt_d20,
      small,rate_bounds.1,rate_bounds.2]
  have ht := Dropped.offset a.1 a.2 x X (by linarith only [v.ends.start.y])
    p.u h.uy h.uY v.qu (by ring)
  have base : 164/100*(1-q.a-(F 0).a) ≤ e := by
    rcases le_total e 0 with z|z
    · have r := Dropped.anchors v.qt v.ends.start p.t x ht h.tx h.ty rfl small z
      linarith only [r,z]
    · linarith only [due,z]
  rcases le_total 0 d with z|z
  · linarith only [base,cap,z]
  have k := Dropped.radial n v.gq (by linarith only [cap,h.gX,z]) ht h.gy
    (show d=q.θ-(F 6).θ by rfl) (by linarith only [hp,hu]) z
  rcases le_total (-20/100) d with d₀|d₀
  · linarith only [base,k.2 d₀,z]
  · linarith only [due,k.1,d₀,hp]

def dropBox : Domain :=
  ![⟨490000,-658000,-1742000,540000,-400000,-1689000⟩,
    ⟨1400000,-630000,-2024582,1657000,30000,-1553343⟩,
    ⟨620000,350000,-2373648,1657000,1410000,-1535889⟩,
    ⟨880000,-460000,-820305,1657000,370000,-139626⟩,
    ⟨640000,-1400000,767944,1340000,-720000,1308997⟩,
    ⟨880000,-700000,767944,1657000,280000,1553344⟩,
    ⟨1300000,230000,1530000,1581000,770000,1565590⟩,
    ⟨342000,-40000,-535000,657010,150000,-390000⟩]

def dropRow : Row :=
  .pair 0 6 ⟨164000000,0,100000000⟩ ⟨164000000,0,-100000000⟩ (-13840734000000)

theorem from_dropBox (c : Carrier q F) (h : Input F) (p : Located dropBox F) :
    dropRow.Holds F := by
  have a : Bin.Contains ⟨490000,-658000,-1742000,540000,-400000,-1689000⟩ (F 0) (origin F) := p 0
  have g : Bin.Contains ⟨1300000,230000,1530000,1581000,770000,1565590⟩ (F 6) (origin F) := p 6
  have u : Bin.Contains ⟨342000,-40000,-535000,657010,150000,-390000⟩ (F 7) (origin F) := p 7
  obtain ⟨ax,_,at',aX,aY,aT⟩ := a
  obtain ⟨_,gy,gt,gX,_,gT⟩ := g
  obtain ⟨_,uy,ut,uX,uY,uT⟩ := u
  norm_num [localX,localY,rot] at ax at' aX aY aT gy gt gX gT uy ut uY uT
  have r : Drop F := by
    constructor <;> linarith only [ax,at',aX,aY,aT,gy,gt,gX,gT,uy,ut,uY,uT,
      pi_lt_d20,pi_gt_d20]
  have k := c.from_drop h.outer r
  unfold Low at k
  simp only [dropRow,Row.Holds,Row.pair_value,Weight.value,localX,rot]
  push_cast
  linarith only [k,pi_lt_d20]

end
end ElevenPilot.Clearing
