module
public import ShortProof
@[expose] public section
namespace ElevenPilot.Short
set_option maxHeartbeats 500000000
set_option maxRecDepth 16384
private def path87_0 : Script := (.hit .q)
private def script87 (_j _k : ℕ) : Script := path87_0
theorem row87 : Row 87 := row_sound (s:=script87) (by decide +kernel)

end ElevenPilot.Short
