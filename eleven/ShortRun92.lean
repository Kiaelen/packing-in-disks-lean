module
public import ShortProof
@[expose] public section
namespace ElevenPilot.Short
set_option maxHeartbeats 500000000
set_option maxRecDepth 16384
private def path92_0 : Script := (.hit .q)
private def path92_1 : Script := (.hit .u)
private def script92 (j _k : ℕ) : Script := (if j < 135 then (if j < 125 then (if j < 117 then (if j < 115 then path92_0 else path92_1) else (if j < 119 then path92_0 else path92_1)) else (if j < 129 then path92_1 else (if j < 131 then path92_1 else (if j < 133 then path92_1 else path92_0)))) else (if j < 142 then (if j < 139 then (if j < 137 then path92_1 else path92_0) else (if j < 140 then path92_1 else path92_0)) else (if j < 145 then (if j < 143 then path92_0 else path92_1) else path92_1)))
theorem row92 : Row 92 := row_sound (s:=script92) (by decide +kernel)

end ElevenPilot.Short
