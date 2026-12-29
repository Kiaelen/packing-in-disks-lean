module
public import ShortProof
@[expose] public section
namespace ElevenPilot.Short
set_option maxHeartbeats 500000000
set_option maxRecDepth 16384
private def path86_0 : Script := (.hit .u)
private def script86 (_j _k : ℕ) : Script := path86_0
theorem row86 : Row 86 := row_sound (s:=script86) (by decide +kernel)

end ElevenPilot.Short
