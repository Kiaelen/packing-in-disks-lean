module
public import RimChartTable
@[expose] public section

/-! ## Checking the rational axis approximations -/
namespace ElevenPilot.Clearing
open Real Twelve ElevenRoot Quadratic
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

structure Sound (p : Sample) : Prop where
  x : |val p.x| ≤ 166/100
  y : |val p.y| ≤ 166/100
  c : |val p.c| ≤ 1
  s : |val p.s| ≤ 1
  X : |val p.X| ≤ 166/100
  Y : |val p.Y| ≤ 166/100
  px : |val p.c*val p.x-val p.s*val p.y-val p.X| ≤ 3/1000000
  py : |val p.s*val p.x+val p.c*val p.y-val p.Y| ≤ 3/1000000
  ca : |cos (val p.a+π)-val p.c| ≤ 2/100000
  sa : |sin (val p.a+π)-val p.s| ≤ 2/100000

private theorem trig (p : Sample) (hk : p.k ≤ 184320)
    (ha : |val p.a+π-p.k*turnUnit| ≤ 1/100000)
    (hc : |turnCos p.k-10000*p.c| ≤ 99990)
    (hs : |turnSin p.k-10000*p.s| ≤ 99990) :
    |cos (val p.a+π)-val p.c| ≤ 2/100000 ∧
    |sin (val p.a+π)-val p.s| ≤ 2/100000 := by
  have hc' : |(turnCos p.k:ℝ)-10000*p.c| ≤ 99990 := by exact_mod_cast hc
  have hs' : |(turnSin p.k:ℝ)-10000*p.s| ≤ 99990 := by exact_mod_cast hs
  constructor
  · refine (abs_sub_le _ (cos (p.k*turnUnit)) _).trans ?_
    have h := (abs_cos_sub_cos_le _ _).trans ha
    have hh := turnCos_ok hk
    simp only [val] at h ⊢
    rw [←abs_neg,neg_sub] at hh
    rw [abs_le] at hh hc'
    rw [←le_sub_iff_add_le']
    apply abs_le.mpr
    constructor <;> linarith only [h,hh,hc']
  · refine (abs_sub_le _ (sin (p.k*turnUnit)) _).trans ?_
    have h := (abs_sin_sub_sin_le _ _).trans ha
    have hh := turnSin_ok hk
    simp only [val] at h ⊢
    rw [abs_le] at hh hs'
    rw [←le_sub_iff_add_le']
    apply abs_le.mpr
    constructor <;> linarith only [h,hh,hs']

theorem sound (i : Fin 8) : Sound (model i) := by
  have t := trig (model i) (by fin_cases i <;> decide +kernel)
    (by
      fin_cases i <;> norm_num [model,val,turnUnit] <;>
        apply abs_le.mpr <;> constructor <;> linarith only [pi_gt_d20,pi_lt_d20])
    (by fin_cases i <;> decide +kernel)
    (by fin_cases i <;> decide +kernel)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,t.1,t.2⟩
  all_goals fin_cases i <;> norm_num [model,val]

end
end ElevenPilot.Clearing
