module
public import ShortBound
public import ShortTable

@[expose] public section
/-! ## A short-sector localization theorem

The input angles are real lifts. In a cyclic list indexed from zero,
the anchor A is the outer square at index seven with one turn subtracted.
The squares B and C are at indices zero and one. The parameter α sets
the common frame for the two output estimates.
-/
namespace ElevenPilot.Short.Narrow
open Twelve Real
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def lowerPrice (A : Square) (α : ℝ) :=
  A.θ-α+94/100*(A.b-397530/1000000)
def upperPrice (T : Square) (α : ℝ) :=
  T.θ-α-π/2-(13409/10000*T.a-72433273/100000000)

structure Sector (A B C T : Square) : Prop where
  na : Normalized A
  nb : Normalized B
  nc : Normalized C
  oa : ¬Inner A
  ob : ¬Inner B
  oc : ¬Inner C
  it : Inner T
  wa : inWall A
  wb : inWall B
  wc : inWall C
  sab : ∀ z, A.inside z → ¬B.inside z
  sbc : ∀ z, B.inside z → ¬C.inside z
  sct : ∀ z, C.inside z → ¬T.inside z
  dab : direction A ≤ direction B
  dbc : direction B ≤ direction C
  dct : direction C ≤ direction T

end
end ElevenPilot.Short.Narrow
