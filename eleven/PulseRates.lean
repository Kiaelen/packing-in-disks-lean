module
public import PulseLow
public import PulsePivot
@[expose] public section

/-!
## Exact rational tests for the scalar endpoint conditions

The geometric proof uses arbitrary real coordinates. The auxiliary
parameters of a strip may be rational. Both their definitions and
their comparisons are replayed by reduction in the Lean kernel.
-/
namespace ElevenPilot.Badge.Pulse.Rates
open Real Twelve Pressure
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def lower (i : ℤ) : ℚ :=
  if 0 ≤ i then (i:ℚ)*1704423097/100000000000000 else (i:ℚ)*1704423098/100000000000000

def small : ℚ := 171124/100000
def large : ℚ := 171125/100000
def l (P r : ℚ) := 1/2-r*(P-1)
def m (P r : ℚ) := -(48/100)*(P-3/2)-min 0 r/2
def k (P r : ℚ) := 1/3-min 0 r*(P-1)/6+max 0 r/4
def curve (P r v : ℚ) := P-3/2-l P r*v+m P r*v^2+k P r*v^3
def base (P r v : ℚ) := P-3/2-(l P r-max 0 (m P r*v+k P r*v^2))*v
def der (P r t : ℚ) :=
  let z := 504/1000+r
  l P r-max 0 (m P r)*(z+t)-k P r*(z^2+z*t+t^2)
def cap (P r t : ℚ) := large*max 0 (curve P r t)
def due (P r t : ℚ) := t+cap P r t
def rebate (P r t : ℚ) := t+264/100*cap P r t-82/100*(77/1000)
def coeff0 (P : ℚ) := large*(P-3/2)
def coeff1 (P r : ℚ) := 1-small*l P r
def coeff2 (P L : ℚ) := -(large*(P-3/2))*(1/2-L^2/24)
def coeff3 (P r : ℚ) := small*l P r/6
def offset (r V : ℚ) := V-V^3/6-r+min 0 r*V^2/2
def gradient (P r V L : ℚ) :=
  1-small*(1/2+(P-1-V/2)*offset r V)*(1-(L-V)^2/6)

def ends (P r V L G : ℚ) : Bool :=
  decide (0 ≤ V ∧ 245/1000+r ≤ V ∧ V ≤ 35/100 ∧ V ≤ L ∧ L ≤ 71/100 ∧
    base P r V ≤ 22/1000 ∧ 0 ≤ l P r ∧ 0 ≤ offset r V ∧
    coeff0 P < G ∧ 3*coeff0 P + coeff1 P r*L < 3*G ∧
    3*coeff0 P + 2*coeff1 P r*L + coeff2 P L*L^2 < 3*G ∧
    coeff0 P + coeff1 P r*L + coeff2 P L*L^2 + coeff3 P r*L^3 < G ∧
    V + large*(22/1000) < G ∧
    V + large*(22/1000) + gradient P r V L*(L-V) < G)

def tail (P r V Q : ℚ) : Bool :=
  decide (V ≤ Q ∧ 0 ≤ der P r V ∧ 0 ≤ der P r Q ∧ curve P r Q ≤ 0)

def segment (P r a b x y : ℚ) : Bool :=
  decide (0 ≤ m P r+k P r*(2*a+b) ∧ due P r a < x ∧ due P r b < x ∧
    rebate P r a < y ∧ rebate P r b < y)

theorem lower_ok (i : ℤ) : (lower i:ℝ) ≤ tick i := by
  unfold lower tick turnUnit
  split
  · next hi =>
    push_cast
    linarith only [mul_le_mul_of_nonneg_left pi_gt_d20.le (by exact_mod_cast hi : 0 ≤ (i:ℝ)),
      (by exact_mod_cast hi : 0 ≤ (i:ℝ))]
  · next hi =>
    have hu : (i:ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hi).le
    push_cast
    linarith only [mul_le_mul_of_nonpos_left pi_lt_d20.le hu,hu]

variable {P r V Q L G a b x y : ℚ}

theorem tail_ok (h : tail P r V Q = true) : Tail P r V Q := by
  unfold tail at h
  replace h := of_decide_eq_true h
  simp only [der,curve,l,m,k] at h
  simp only [← Rat.cast_le (K:=ℝ),Rat.cast_min,Rat.cast_max,Rat.cast_ofNat,
    Rat.cast_zero,Rat.cast_one,Rat.cast_mul,Rat.cast_div,Rat.cast_add,Rat.cast_sub,
    Rat.cast_neg,Rat.cast_pow] at h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  constructor <;> assumption

theorem segment_ok (h : segment P r a b x y = true) : Segment P r a b x y := by
  unfold segment at h
  replace h := of_decide_eq_true h
  simp only [due,rebate,cap,curve,l,m,k,large] at h
  simp only [← Rat.cast_le (K:=ℝ),← Rat.cast_lt (K:=ℝ),Rat.cast_min,Rat.cast_max,Rat.cast_ofNat,
    Rat.cast_zero,Rat.cast_one,Rat.cast_mul,Rat.cast_div,Rat.cast_add,Rat.cast_sub,
    Rat.cast_neg,Rat.cast_pow] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  constructor <;> assumption

theorem ends_ok (h : ends P r V L G = true) : Ends P r V L G := by
  unfold ends at h
  replace h := of_decide_eq_true h
  simp only [base,coeff0,coeff1,coeff2,coeff3,gradient,offset,
    l,m,k,small,large] at h
  simp only [← Rat.cast_le (K:=ℝ),← Rat.cast_lt (K:=ℝ),Rat.cast_min,Rat.cast_max,Rat.cast_ofNat,
    Rat.cast_zero,Rat.cast_one,Rat.cast_mul,Rat.cast_div,Rat.cast_add,Rat.cast_sub,
    Rat.cast_neg,Rat.cast_pow] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄⟩ := h
  constructor <;> assumption

end ElevenPilot.Badge.Pulse.Rates
