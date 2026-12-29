module
public import ClearingZoom7
public import RimChartTable
public import ShortCloseData
@[expose] public section

/-! ## The small terminal box enters the analytic chart -/
namespace ElevenPilot.Clearing
open Real Twelve Short Pressure
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def reaches (a b : Bin) (r : Sample) : Bool :=
  decide (r.x-5000 ≤ a.x ∧ a.X ≤ r.x+5000 ∧ r.y-5000 ≤ a.y ∧ a.Y ≤ r.y+5000 ∧
    r.a-5000+b.T ≤ a.t ∧ a.T ≤ r.a+5000+b.t)

theorem reaches_sound {a b : Bin} {r : Sample} {q g : Square} {z : ℝ}
    (u : a.Contains q z) (v : b.Contains g z) (ok : reaches a b r=true) :
    |q.a-val r.x| ≤ 5/1000 ∧ |q.b-val r.y| ≤ 5/1000 ∧
    |q.θ-g.θ-val r.a| ≤ 5/1000 := by
  obtain ⟨j,k,l,m,n,o⟩ := of_decide_eq_true ok
  have h1 := Int.cast_le (R:=ℝ) |>.mpr j
  have h2 := Int.cast_le (R:=ℝ) |>.mpr k
  have h3 := Int.cast_le (R:=ℝ) |>.mpr l
  have h4 := Int.cast_le (R:=ℝ) |>.mpr m
  have h5 := Int.cast_le (R:=ℝ) |>.mpr n
  have h6 := Int.cast_le (R:=ℝ) |>.mpr o
  push_cast at h1 h2 h3 h4 h5 h6
  obtain ⟨ux,uy,ut,uX,uY,uT⟩ := u
  have vt := v.t
  have vT := v.T
  unfold localX at ux uX
  unfold localY at uy uY
  unfold rot at ut uT vt vT
  unfold val
  exact ⟨abs_le.mpr ⟨by linarith only [h1,ux],by linarith only [h2,uX]⟩,
    abs_le.mpr ⟨by linarith only [h3,uy],by linarith only [h4,uY]⟩,
    abs_le.mpr ⟨by linarith only [h5,ut,vT],by linarith only [h6,uT,vt]⟩⟩

open ClearingZoom7

theorem reach : eachSite (fun i => reaches (result i) (result 6) (model i))=true := by
  decide +kernel

theorem insideChart {F : Sites} (p : Located result F) : Simple F :=
  fun i => reaches_sound (p i) (p 6) (eachSite_sound reach i)

theorem insideEnds {F : Sites} (p : Located result F) :
    Short.Align.Close (F 6) (mirror (F 0)) (π+(F 0).θ-(F 6).θ) := by
  have h : Bin.Contains ⟨476043,-540494,-1670712,476317,-540065,-1670244⟩
      (F 0) (origin F) := p 0
  have v : Bin.Contains ⟨1523649,397083,1470898,1523952,397666,1471361⟩
      (F 6) (origin F) := p 6
  obtain ⟨tx,ty,_,tX,tY,tT⟩ := h
  obtain ⟨ax,ay,at',aX,aY,_⟩ := v
  norm_num [localX,localY,rot] at tx ty tX tY tT ax ay at' aX aY
  have c : rate*((F 6).a+(F 0).a-2) ≤ 5/10000 := by
    have d : (F 6).a+(F 0).a-2 ≤ 27/100000 := by linarith only [aX,tX]
    linarith only [mul_le_mul_of_nonneg_left d rate_pos.le,rate_bounds.2]
  constructor <;> (try simp only [mirror,Short.Align.lead,Short.Align.tail]) <;>
    linarith only [tx,ty,tX,tY,tT,ax,ay,at',aX,aY,c,pi_lt_d20]

end
end ElevenPilot.Clearing
