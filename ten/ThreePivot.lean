module
public import ThreeBoxes
@[expose] public section
namespace Twelve.Three
open Real
noncomputable section

def pivot (q : Square) : ℝ := max 1120 (min 1760 (1440+800*(q.b-q.a)))
def phase (q : Square) : ℝ := max 1120 (min 1760 (1440+800*(q.b-q.a))) * unit
def level (v : ℤ) : ℤ := max 112000000 (min 176000000 (144000000+800*v))

theorem phase_range (q : Square) : 35*π/180 ≤ phase q ∧ phase q ≤ 55*π/180 := by
  have hl : 1120 ≤ pivot q := le_max_left _ _
  have hu : pivot q ≤ 1760 := max_le (by norm_num) (min_le_left _ _)
  change _ ≤ pivot q * unit ∧ pivot q * unit ≤ _
  constructor
  · linarith only [angle_unit,mul_le_mul_of_nonneg_right hl unit_pos.le]
  · linarith only [angle_unit,mul_le_mul_of_nonneg_right hu unit_pos.le]

private theorem pivot_bounds {q : Square} {w : Cell} (hq : Fits w q) :
    (level (w.b-w.c):ℝ) ≤ 100000*pivot q ∧ 100000*pivot q ≤ (level (w.d-w.a):ℝ) := by
  obtain ⟨a,b,c,d⟩ := hq
  unfold level pivot
  push_cast
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 100000),
    mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 100000)]
  constructor
  · apply max_le_max (by norm_num)
    apply min_le_min (by norm_num)
    linarith
  · apply max_le_max (by norm_num)
    apply min_le_min (by norm_num)
    linarith

theorem phase_inside {q : Square} {w : Cell} {l u : ℤ} (hq : Fits w q)
    (hl : l*100000 ≤ level (w.b-w.c)) (hu : level (w.d-w.a) < u*100000) :
    (l:ℝ)*unit ≤ phase q ∧ phase q < (u:ℝ)*unit := by
  obtain ⟨a,b⟩ := pivot_bounds hq
  have c := (Int.cast_le (R:=ℝ)).mpr hl
  have d := (Int.cast_lt (R:=ℝ)).mpr hu
  simp only [Int.cast_mul,Int.cast_ofNat] at c d
  change _ ≤ pivot q * unit ∧ pivot q * unit < _
  exact ⟨mul_le_mul_of_nonneg_right (by linarith) unit_pos.le,
    mul_lt_mul_of_pos_right (by linarith) unit_pos⟩

theorem phase_outside {q : Square} {w : Cell} {l u : ℤ} (hq : Fits w q)
    (hl : level (w.d-w.a) ≤ l*100000) (hu : u*100000 ≤ level (w.b-w.c)) :
    phase q ≤ (l:ℝ)*unit ∧ (u:ℝ)*unit ≤ phase q := by
  obtain ⟨a,b⟩ := pivot_bounds hq
  have c := (Int.cast_le (R:=ℝ)).mpr hl
  have d := (Int.cast_le (R:=ℝ)).mpr hu
  simp only [Int.cast_mul,Int.cast_ofNat] at c d
  change pivot q * unit ≤ _ ∧ _ ≤ pivot q * unit
  exact ⟨mul_le_mul_of_nonneg_right (by linarith) unit_pos.le,
    mul_le_mul_of_nonneg_right (by linarith) unit_pos.le⟩

end
end Twelve.Three
