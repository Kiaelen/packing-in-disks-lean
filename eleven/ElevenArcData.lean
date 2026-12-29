module

public import DiskTwelveCore

@[expose] public section

/-! ## Test circle and distinguished subarc for eleven squares -/
namespace ElevenOuter
open Real
noncomputable section

def r : ℝ := 1333/1000
def width : ℝ := 3972*π/18000
def hi (x y : ℝ) : ℝ :=
  min (arccos ((x-1/2)/r))
    (min (arcsin ((y+1/2)/r)) (if y<0 ∧ x+1/2<r then -arccos ((x+1/2)/r) else π/2))
def lo (x y : ℝ) := -hi x (-y)
def beta (x y : ℝ) := Real.arctan (y/x)

end
end ElevenOuter
