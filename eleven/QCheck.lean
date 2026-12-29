module
public import QData
@[expose] public section
namespace ElevenRoot
open Quadratic
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem checked : Certified equations preconditioner denominator where
  pos := by decide +kernel
  rows := by
    intro i
    fin_cases i <;> decide +kernel

theorem solution : ∃! x, x ∈ cube 26 ∧ val equations x = 0 :=
  exact_root checked
end ElevenRoot
