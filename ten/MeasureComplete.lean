module

public import AutoCert
public import NarrowS0
public import NarrowS1
public import NarrowS2
public import NarrowS3
public import NarrowS4
public import NarrowS5
public import NarrowS6
public import NarrowS7
public import NarrowS8
public import NarrowS9
public import NarrowS10
public import NarrowS11
public import NarrowS12
public import NarrowS13
public import NarrowS14
public import NarrowS15
public import NarrowS16
public import InnerTree
public import AnyTree

@[expose] public section
namespace AutoPilot.Complete

def lt0 : KDTree := .splitY AutoPilot.NarrowS1.shardTree AutoPilot.NarrowS2.shardTree
theorem lp0 : checkTree 0 ⟨104857600000,209715200000,0,104857600000⟩ lt0 = true := splitY_compose AutoPilot.NarrowS1.shardOk AutoPilot.NarrowS2.shardOk
def lt1 : KDTree := .splitY AutoPilot.NarrowS4.shardTree AutoPilot.NarrowS5.shardTree
theorem lp1 : checkTree 0 ⟨157286400000,209715200000,104857600000,209715200000⟩ lt1 = true := splitY_compose AutoPilot.NarrowS4.shardOk AutoPilot.NarrowS5.shardOk
def lt2 : KDTree := .splitX AutoPilot.NarrowS3.shardTree lt1
theorem lp2 : checkTree 0 ⟨104857600000,209715200000,104857600000,209715200000⟩ lt2 = true := splitX_compose AutoPilot.NarrowS3.shardOk lp1
def lt3 : KDTree := .splitY lt0 lt2
theorem lp3 : checkTree 0 ⟨104857600000,209715200000,0,209715200000⟩ lt3 = true := splitY_compose lp0 lp2
def lt4 : KDTree := .splitX AutoPilot.NarrowS0.shardTree lt3
theorem lp4 : checkTree 0 ⟨0,209715200000,0,209715200000⟩ lt4 = true := splitX_compose AutoPilot.NarrowS0.shardOk lp3
def lt5 : KDTree := .splitY lt4 AutoPilot.NarrowS6.shardTree
theorem lp5 : checkTree 0 ⟨0,209715200000,0,419430400000⟩ lt5 = true := splitY_compose lp4 AutoPilot.NarrowS6.shardOk
def lt6 : KDTree := .splitX AutoPilot.NarrowS8.shardTree AutoPilot.NarrowS9.shardTree
theorem lp6 : checkTree 0 ⟨209715200000,262144000000,52428800000,104857600000⟩ lt6 = true := splitX_compose AutoPilot.NarrowS8.shardOk AutoPilot.NarrowS9.shardOk
def lt7 : KDTree := .splitY AutoPilot.NarrowS7.shardTree lt6
theorem lp7 : checkTree 0 ⟨209715200000,262144000000,0,104857600000⟩ lt7 = true := splitY_compose AutoPilot.NarrowS7.shardOk lp6
def lt8 : KDTree := .splitX lt7 AutoPilot.NarrowS10.shardTree
theorem lp8 : checkTree 0 ⟨209715200000,314572800000,0,104857600000⟩ lt8 = true := splitX_compose lp7 AutoPilot.NarrowS10.shardOk
def lt9 : KDTree := .splitX AutoPilot.NarrowS11.shardTree AutoPilot.NarrowS12.shardTree
theorem lp9 : checkTree 0 ⟨209715200000,314572800000,104857600000,209715200000⟩ lt9 = true := splitX_compose AutoPilot.NarrowS11.shardOk AutoPilot.NarrowS12.shardOk
def lt10 : KDTree := .splitY lt8 lt9
theorem lp10 : checkTree 0 ⟨209715200000,314572800000,0,209715200000⟩ lt10 = true := splitY_compose lp8 lp9
def lt11 : KDTree := .splitX lt10 AutoPilot.NarrowS13.shardTree
theorem lp11 : checkTree 0 ⟨209715200000,419430400000,0,209715200000⟩ lt11 = true := splitX_compose lp10 AutoPilot.NarrowS13.shardOk
def lt12 : KDTree := .splitY lt11 AutoPilot.NarrowS14.shardTree
theorem lp12 : checkTree 0 ⟨209715200000,419430400000,0,419430400000⟩ lt12 = true := splitY_compose lp11 AutoPilot.NarrowS14.shardOk
def lt13 : KDTree := .splitX lt5 lt12
theorem lp13 : checkTree 0 ⟨0,419430400000,0,419430400000⟩ lt13 = true := splitX_compose lp5 lp12
def lt14 : KDTree := .splitY lt13 AutoPilot.NarrowS15.shardTree
theorem lp14 : checkTree 0 ⟨0,419430400000,0,838860800000⟩ lt14 = true := splitY_compose lp13 AutoPilot.NarrowS15.shardOk
def lt15 : KDTree := .splitX lt14 AutoPilot.NarrowS16.shardTree
theorem lp15 : checkTree 0 ⟨0,838860800000,0,838860800000⟩ lt15 = true := splitX_compose lp14 AutoPilot.NarrowS16.shardOk

theorem narrow_measure_bound : ∀ x y : ℝ, RealDomain 0 x y → (boundNum 0 : ℝ) * (2 * Real.pi) ≤ weightedMeasure x y :=
  cover_domain 0 lt15 lp15

theorem measure_py_complete_contradiction
    (p : Fin 10 → ℝ × ℝ)
    (h0 : ∀ i : Fin 3, RealDomain 0 (p ⟨i.1, by omega⟩).1 (p ⟨i.1, by omega⟩).2)
    (h1 : RealDomain 1 (p ⟨3, by omega⟩).1 (p ⟨3, by omega⟩).2)
    (h2 : ∀ i : Fin 6, RealDomain 2 (p ⟨i.1 + 4, by omega⟩).1 (p ⟨i.1 + 4, by omega⟩).2)
    (hbudget : ∑ i : Fin 10, weightedMeasure (p i).1 (p i).2 ≤ 999999 * (2 * Real.pi)) : False := by
  have hA0 := narrow_measure_bound _ _ (h0 ⟨0, by decide⟩)
  have hA1 := narrow_measure_bound _ _ (h0 ⟨1, by decide⟩)
  have hA2 := narrow_measure_bound _ _ (h0 ⟨2, by decide⟩)
  have hB  := AutoPilot.Inner.inner_measure_bound _ _ h1
  have hC0 := AutoPilot.Any.any_measure_bound _ _ (h2 ⟨0, by decide⟩)
  have hC1 := AutoPilot.Any.any_measure_bound _ _ (h2 ⟨1, by decide⟩)
  have hC2 := AutoPilot.Any.any_measure_bound _ _ (h2 ⟨2, by decide⟩)
  have hC3 := AutoPilot.Any.any_measure_bound _ _ (h2 ⟨3, by decide⟩)
  have hC4 := AutoPilot.Any.any_measure_bound _ _ (h2 ⟨4, by decide⟩)
  have hC5 := AutoPilot.Any.any_measure_bound _ _ (h2 ⟨5, by decide⟩)
  have hsum : ∑ i : Fin 10, weightedMeasure (p i).1 (p i).2 =
      weightedMeasure (p 0).1 (p 0).2 + weightedMeasure (p 1).1 (p 1).2 +
      weightedMeasure (p 2).1 (p 2).2 + weightedMeasure (p 3).1 (p 3).2 +
      weightedMeasure (p 4).1 (p 4).2 + weightedMeasure (p 5).1 (p 5).2 +
      weightedMeasure (p 6).1 (p 6).2 + weightedMeasure (p 7).1 (p 7).2 +
      weightedMeasure (p 8).1 (p 8).2 + weightedMeasure (p 9).1 (p 9).2 := by
    simp [Fin.sum_univ_succ]; ring
  rw [hsum] at hbudget
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  unfold boundNum at hA0 hA1 hA2 hB hC0 hC1 hC2 hC3 hC4 hC5
  norm_num at hA0 hA1 hA2 hB hC0 hC1 hC2 hC3 hC4 hC5
  linarith

end AutoPilot.Complete
