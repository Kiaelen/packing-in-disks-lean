module
public import ClearingGuard
public import ShortFocus
public import RimEntry

@[expose] public section
/-! ## An affine lower bound on the short path at large outer heights -/
namespace ElevenPilot.Clearing
open Real Twelve Pressure StarterPanel
noncomputable section
set_option maxHeartbeats 2200000

def Focused (F : Sites) : Prop :=
  56/100 ≤ (F 6).b → -(F 0).b ≤ 49/100 →
    65/100*(F 6).b - 18/10*(F 0).b - 11949/10000 ≤ π + (F 0).θ - (F 6).θ

def focusEnough (B : Domain) : Bool := decide (560000 ≤ (B 6).y ∧ -490000 ≤ (B 0).y)

def focusRow : Row :=
  .pair 0 6 ⟨0,180000000,100000000⟩ ⟨0,-65000000,-100000000⟩ 433649266000000

variable {F : Sites} {B : Domain} {q t u S G : Square} {O : Fin 8 → Square} {s p : ℝ} {b c : Bool}

theorem focus_holds (h : Focused F) (k : Located B F) (e : focusEnough B=true) :
    focusRow.Holds F := by
  obtain ⟨x,y⟩ := of_decide_eq_true e
  have r := (Int.cast_le (R:=ℝ) |>.mpr x).trans (k 6).y
  have w := (Int.cast_le (R:=ℝ) |>.mpr y).trans (k 0).y
  norm_num [Short.localY] at r w
  have price := h (by linarith only [r]) (by linarith only [w])
  simp only [focusRow,Row.Holds,Row.pair_value,Weight.value,Short.localY,rot]
  push_cast
  linarith only [price,pi_lt_d20]

private theorem buildFocus (h : Outside F) (hg : G=F 6)
    (x : S.a=(F 0).a) (y : S.b= -(F 0).b)
    (a : p=π+(F 0).θ-(F 6).θ)
    (r : Short.Wide.Anchor G → Short.Wide.Turn S → Short.Focus.Range G.b S.b →
      Short.Focus.cost G.b S.b ≤ p) : Focused F := by
  subst G
  intro l u
  have start : Short.Wide.Anchor (F 6) := ⟨h.seven.x,h.seven.y,h.seven.Y⟩
  have turn : Short.Wide.Turn S :=
    ⟨by rw [x];linarith only [h.tx], by rw [y];linarith only [h.barrier],
     by rw [x];exact h.t.X, by rw [y];exact h.t.Y⟩
  have hr := r start turn (by rw [y];exact ⟨l,h.seven.Y,h.barrier.le,u⟩)
  rw [y,a] at hr
  unfold Short.Focus.cost Short.Focus.incoming Short.Focus.outgoing at hr
  linarith only [hr]

theorem focusFront (h : ThreeCore q t u O s 2 3 3) (hs : s≤R^2)
    (d : Outside (front t u O c)) : Focused (front t u O c) := by
  refine buildFocus (G:=O 7) (S:=Pressure.face (mirror t) c)
    (p:=t.θ+axis c-(O 7).θ+π) d rfl rfl ?_ ?_ (Short.Focus.direct h hs)
  · change _ = -(-(Pressure.face (mirror t) c).b)
    rw [neg_neg]
  · change _ = π+ -(Pressure.face (mirror t) c).θ-(O 7).θ
    rw [face_angle]
    simp only [mirror]
    ring

theorem focusBack (h : ThreeCore q t u O s 2 3 3) (hs : s≤R^2)
    (d : Outside (back q u O b)) : Focused (back q u O b) := by
  refine buildFocus (G:=mirror (O 2)) (S:=Pressure.face q b)
    (p:= -q.θ+axis b+(O 2).θ-π) d rfl rfl ?_ ?_ (Short.Focus.reverse h hs)
  · change _ = -(-(Pressure.face q b).b)
    rw [neg_neg]
  · change _ = π+ -(jump (Pressure.face q b) 1).θ- -(O 2).θ
    simp only [jump,face_angle,Int.cast_one]
    ring

end
end ElevenPilot.Clearing
