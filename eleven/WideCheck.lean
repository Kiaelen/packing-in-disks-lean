module
public import WideData
@[expose] public section
set_option Elab.async false
namespace LocalEleven
open Quadratic ElevenRoot
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

set_option maxHeartbeats 8000000

theorem multipliers : ∀ r, W.rowOK r = true := by decide +kernel
theorem error_budget : 20000*W.charge wideFee < gain := by decide +kernel

theorem dominance0 : W.colOK gain 0 = true := by decide +kernel

theorem dominance1 : W.colOK gain 1 = true := by decide +kernel

theorem dominance2 : W.colOK gain 2 = true := by decide +kernel

theorem dominance3 : W.colOK gain 3 = true := by decide +kernel

theorem dominance4 : W.colOK gain 4 = true := by decide +kernel

theorem dominance5 : W.colOK gain 5 = true := by decide +kernel

theorem dominance6 : W.colOK gain 6 = true := by decide +kernel

theorem dominance7 : W.colOK gain 7 = true := by decide +kernel

theorem dominance8 : W.colOK gain 8 = true := by decide +kernel

theorem dominance9 : W.colOK gain 9 = true := by decide +kernel

theorem dominance10 : W.colOK gain 10 = true := by decide +kernel

theorem dominance11 : W.colOK gain 11 = true := by decide +kernel

theorem dominance12 : W.colOK gain 12 = true := by decide +kernel

theorem dominance13 : W.colOK gain 13 = true := by decide +kernel

theorem dominance14 : W.colOK gain 14 = true := by decide +kernel

theorem dominance15 : W.colOK gain 15 = true := by decide +kernel

theorem dominance16 : W.colOK gain 16 = true := by decide +kernel

theorem dominance17 : W.colOK gain 17 = true := by decide +kernel

theorem dominance18 : W.colOK gain 18 = true := by decide +kernel

theorem dominance19 : W.colOK gain 19 = true := by decide +kernel

theorem dominance20 : W.colOK gain 20 = true := by decide +kernel

theorem dominance21 : W.colOK gain 21 = true := by decide +kernel

theorem dominance22 : W.colOK gain 22 = true := by decide +kernel

theorem dominance23 : W.colOK gain 23 = true := by decide +kernel

theorem dominance24 : W.colOK gain 24 = true := by decide +kernel

theorem dominance25 : W.colOK gain 25 = true := by decide +kernel

theorem dominance26 : W.colOK gain 26 = true := by decide +kernel

theorem dominance27 : W.colOK gain 27 = true := by decide +kernel

theorem dominance28 : W.colOK gain 28 = true := by decide +kernel

theorem dominance29 : W.colOK gain 29 = true := by decide +kernel

theorem dominance30 : W.colOK gain 30 = true := by decide +kernel

theorem strict_diagonal : ∀ i, W.colOK gain i = true := by
  intro i
  fin_cases i
  · exact dominance0
  · exact dominance1
  · exact dominance2
  · exact dominance3
  · exact dominance4
  · exact dominance5
  · exact dominance6
  · exact dominance7
  · exact dominance8
  · exact dominance9
  · exact dominance10
  · exact dominance11
  · exact dominance12
  · exact dominance13
  · exact dominance14
  · exact dominance15
  · exact dominance16
  · exact dominance17
  · exact dominance18
  · exact dominance19
  · exact dominance20
  · exact dominance21
  · exact dominance22
  · exact dominance23
  · exact dominance24
  · exact dominance25
  · exact dominance26
  · exact dominance27
  · exact dominance28
  · exact dominance29
  · exact dominance30

theorem reduce (x : Vec 31) (hx : ∀ i, |x i| ≤ 1/32)
    (hp : ∀ r, -(wideFee:ℝ)*dist x 0 ≤ W.gap x r) : dist x 0 ≤ 1/10000 :=
  W.shrink x multipliers strict_diagonal (by decide +kernel)
    (by decide +kernel) error_budget hx hp

end LocalEleven
