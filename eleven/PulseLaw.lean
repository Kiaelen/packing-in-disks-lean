module
public import PulseTilt
@[expose] public section

/-!
# Three scalar inequalities at the pivot

The second tariff is used after the transverse coordinate B has
reached one half. It improves the bound on the sum A + B whenever A
is small, which in turn improves the original upper bound on A.
-/
namespace ElevenPilot.Badge.Pulse
open Real Twelve Pressure StarterPanel
noncomputable section
set_option maxHeartbeats 2300000

variable {q t u : Square} {b c : Bool} {K M T : ℝ}

def B (_h : Ridge q t u b c) := (face (mirror t) b).a
def A (_h : Ridge q t u b c) := (face t (!b)).a
def F (_h : Ridge q t u b c) := u.θ-t.θ+axis (!b)+axis c-π+
  rate*((face t (!b)).a+(face (mirror u) c).a-1)
def L (h : Ridge q t u b c) := rate*(A h+B h-1)
def eps (_h : Ridge q t u b c) := t.θ-q.θ+axis b-π
def theta (h : Ridge q t u b c) := (pivot h).θ+q.θ+2*π
def W (h : Ridge q t u b c) := theta h + eps h + rate*(B h-1/2)

theorem excess_nonneg (h : Ridge q t u b c) : 0 ≤ F h := nominal_pair h
theorem cap (h : Ridge q t u b c) : L h ≤ tick 10040 := by
  have ht := h.second.upper
  rw [reverse_across] at ht
  unfold L A B rate tick
  push_cast
  linarith only [mul_le_mul_of_nonneg_right ht turnUnit_pos.le]

theorem incoming (h : Ridge q t u b c) (s : Sweep K)
    (hl : FaceBound (mirror (pivot h)) s.five M) :
    W h+M+rate-π/2 ≤ max K (L h-F h) := by
  let z := axis b+rate*((face (mirror t) b).a+1/2)
  let w := axis c+rate*((face (mirror u) c).a+1/2)
  have r := left h s (z:=z) (w:=w) (h.first.lead_forward 167940) (h.third.lead_forward 167940)
  rw [pivot,show ∀ p, mirror (mirror p) = p from fun p => by simp [mirror]] at hl
  have hz := finish h.leftPath (i:=4) (j:=5) (by decide) r hl
  unfold W theta
  rw [show (pivot h).θ = -(h.leftPath.site 5).θ by rfl]
  rcases min_choice (0:ℝ) (t.θ+z-(u.θ+w)+π/2-K) with h₀|h₀
  · rw [h₀] at hz
    apply le_trans _ (le_max_right _ _)
    unfold w at hz
    unfold L A B F eps
    linarith only [hz,axis_flip b]
  · rw [h₀] at hz
    apply le_trans _ (le_max_left _ _)
    unfold z w at hz
    unfold B eps
    linarith only [hz]

theorem standard (h : Ridge q t u b c) (s : Prefix fare)
    (hr : FaceBound (pivot h) s.two T) :
    T+rate+L h-π/2 ≤ W h := by
  have ho := @Tight.lead 167940 (jump t 1) (!b) (h.second.lift 1)
  rw [show (face (jump t 1) (!b)).a=(face t (!b)).a by cases b <;> rfl] at ho
  have ht := lower h s T hr ho
  dsimp only at ht
  unfold W L A B eps theta
  linarith only [ht]

theorem special (h : Ridge q t u b c) (s : Prefix (Ledger.price Rail.tilt))
    (hr : FaceBound (pivot h) s.two T) (hb : 1/2 ≤ B h) :
    T+rate+L h-π/2-tick 20000*(A h+1/2) ≤ W h := by
  have hi : 3/10 ≤ (face (jump t 1) (!b)).a := by
    rw [show (face (jump t 1) (!b)).a=(face t (!b)).a by cases b <;>rfl]
    exact h.second_low
  have hj : 1/2 ≤ (face (jump t 1) (!b)).b := by
    rw [show (face (jump t 1) (!b)).b=(face t (!b)).b by cases b <;>rfl,reverse_across]
    exact hb
  have ho := @tilted (jump t 1) (!b) (h.second.lift 1) hi hj
  rw [show (face (jump t 1) (!b)).a=(face t (!b)).a by cases b <;> rfl] at ho
  rw [pivot_eq h] at hr
  have r := finish h.rightPath.reflect (i:=1) (j:=2) (by decide)
    (two h.rightPath.reflect ho s) hr
  rw [show (mirror (jump t 1)).θ = -(t.θ+(1:ℤ)*(2*π)) by rfl] at r
  unfold W L A B eps theta rate tick
  rw [pivot_eq h]
  unfold tick at r
  push_cast at r ⊢
  linarith only [r,axis_flip b]

end
end ElevenPilot.Badge.Pulse
