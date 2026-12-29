module
public import ThreeWedge
public import ThreeNormal
public import ThreeAtlas
public import ThreePivot
public import ThreeCount

@[expose] public section
/-! # From outer markers to per-cell angular cuts -/
namespace Twelve.Three
open Real
noncomputable section

set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

def shiftCode (code s : ℕ) : ℕ := code >>> (32 + 12*((code >>> s) &&& 255))

def allSlabs (w : Cell) (L U : ℤ) (code : ℕ) : Bool :=
  slabs w.turn.turn L U (-5760) 2880 160 1440 (code >>> 32) &&
  slabs w.turn L U (-2880) 2880 160 0 (shiftCode code 0) &&
  slabs w L U (0) 2880 160 0 (shiftCode code 8) &&
  slabs w.clock L U (2880) 2880 160 0 (shiftCode code 16) &&
  slabs w.clock.clock L U (5760) 1440 160 0 (shiftCode code 24)

theorem allSlabs_false {w : Cell} {L U : ℤ} {code : ℕ} {q : Square} {α z : ℝ}
    (hw : allSlabs w L U code = true) (hq : Fits w q)
    (ha : -3*π/4 ≤ α ∧ α < 5*π/4)
    (hz : (L:ℝ)*unit < z ∧ z < U*unit)
    (hb : Limited (Height q α) |z-α|) : False := by
  simp only [allSlabs,Bool.and_eq_true] at hw
  obtain ⟨⟨⟨⟨hs0,hs1⟩,hs2⟩,hs3⟩,hs4⟩ := hw
  by_cases hc0 : α < -(π/2)
  · apply slabs_false (t := α+π) hs0 hq.turn.turn (by decide) _ hz
    · simp only [he_turn]
      rw [show α+π-π/2-π/2 = α by ring]
      rw [show ((-5760 : ℤ) : ℝ)*unit+(α+π) = α by push_cast;linarith only [angle_unit]]
      exact hb
    · push_cast
      constructor <;> linarith only [ha.1,hc0,angle_unit]
  by_cases hc1 : α < 0
  · apply slabs_false (t := α+π/2) hs1 hq.turn (by decide) _ hz
    · simp only [he_turn]
      rw [show α+π/2-π/2 = α by ring]
      rw [show ((-2880 : ℤ) : ℝ)*unit+(α+π/2) = α by push_cast;linarith only [angle_unit]]
      exact hb
    · push_cast
      constructor <;> linarith only [hc0,hc1,angle_unit]
  by_cases hc2 : α < π/2
  · apply slabs_false (t := α) hs2 hq (by decide) _ hz
    · rw [show ((0 : ℤ) : ℝ)*unit+(α) = α by push_cast;linarith only [angle_unit]]
      exact hb
    · push_cast
      constructor <;> linarith only [hc1,hc2,angle_unit]
  by_cases hc3 : α < π
  · apply slabs_false (t := α-π/2) hs3 hq.clock (by decide) _ hz
    · simp only [he_clock]
      rw [show α-π/2+π/2 = α by ring]
      rw [show ((2880 : ℤ) : ℝ)*unit+(α-π/2) = α by push_cast;linarith only [angle_unit]]
      exact hb
    · push_cast
      constructor <;> linarith only [hc2,hc3,angle_unit]
  apply slabs_false (t := α-π) hs4 hq.clock.clock (by decide) _ hz
  · simp only [he_clock]
    rw [show α-π+π/2+π/2 = α by ring]
    rw [show ((5760 : ℤ) : ℝ)*unit+(α-π) = α by push_cast;linarith only [angle_unit]]
    exact hb
  · push_cast
    constructor <;> linarith only [hc3,ha.2,angle_unit]

def testCut (r code : ℕ) : Bool :=
  let w := body r
  let L := lowerCut r
  let U := upperCut r
  decide (level (w.d-w.a) ≤ L*100000 ∧ U*100000 ≤ level (w.b-w.c)) ||
    (decide (-1440 ≤ L ∧ U ≤ 4320 ∧ L*100000 ≤ level (w.b-w.c) ∧ level (w.d-w.a) < U*100000)
    && allSlabs w L U code)

def Holds (T : Finset ℝ) (q : Square) (L U : ℝ) : Prop :=
  (L ≤ phase q ∧ phase q < U ∧ Free T q.θ L U) ∨ (phase q ≤ L ∧ U ≤ phase q)

def Inner (q : Square) := 0 ≤ q.a ∧ q.a ≤ 80657/100000 ∧ 0 ≤ q.b ∧ q.b ≤ 80657/100000

def Marked (T : Finset ℝ) (q : Square) := ∀ t ∈ T, ∃ o : Square,
  o.far ≤ 9/2 ∧ TenArc.Marks o t ∧ (∀ p, q.inside p → ¬o.inside p)

theorem holds_of_test {T : Finset ℝ} {q : Square} {r code : ℕ}
    (hq : Fits (body r) q) (hi : Inner q) (hm : Marked T q) (he : testCut r code = true) :
    Holds T q ((lowerCut r : ℝ)*unit) ((upperCut r : ℝ)*unit) := by
  simp only [testCut,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at he
  rcases he with ⟨hl,hu⟩|⟨⟨hl,hu,h0,h1⟩,hw⟩
  · exact .inr (phase_outside hq hl hu)
  have hp := phase_inside hq h0 h1
  refine .inl ⟨hp.1,hp.2,?_⟩
  intro x hx k
  by_contra! h
  obtain ⟨o,ho,ht,hd⟩ := hm x hx
  obtain ⟨α,ha,hα⟩ := normal hd
  have hz : (lowerCut r : ℝ)*unit < x+k*(2*π)-q.θ ∧
      x+k*(2*π)-q.θ < (upperCut r : ℝ)*unit := by constructor <;> linarith
  have hh : -π/4 ≤ x+k*(2*π)-q.θ ∧ x+k*(2*π)-q.θ ≤ 3*π/4 := by
    have h₁ := mul_le_mul_of_nonneg_right ((Int.cast_le (R:=ℝ)).mpr hl) unit_pos.le
    have h₂ := mul_le_mul_of_nonneg_right ((Int.cast_le (R:=ℝ)).mpr hu) unit_pos.le
    push_cast at h₁ h₂
    constructor <;> linarith only [h₁,h₂,angle_unit,hz]
  exact allSlabs_false hw hq ha hz
    (below_of_wall q o α (x+k*(2*π)) ho (TenArc.mark_shift ht k) hh ⟨ha.1,ha.2.le⟩
      (min_height hi α) hα)
