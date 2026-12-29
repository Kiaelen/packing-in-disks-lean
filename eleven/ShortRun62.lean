module
public import ShortProof
@[expose] public section
namespace ElevenPilot.Short
set_option maxHeartbeats 500000000
set_option maxRecDepth 16384
private def path62_0 : Script := (.divide .q false (57500) (.hit .q) (.tidy (.hit .u)))
private def path62_1 : Script := (.divide .t true (7500) (.hit .q) (.tidy (.hit .t)))
private def path62_2 : Script := (.divide .t true (52500) (.hit .q) (.tidy (.hit .t)))
private def path62_3 : Script := (.divide .t false (57500) (.hit .q) (.tidy (.hit .t)))
private def path62_4 : Script := (.divide .t true (47500) (.hit .q) (.tidy (.hit .t)))
private def path62_5 : Script := (.divide .t false (62500) (.hit .q) (.tidy (.hit .t)))
private def script62 (j k : ℕ) : Script := (if j < 136 then (if j < 107 then (if j < 104 then (if j < 102 then (if k < 148 then path62_0 else path62_1) else path62_0) else path62_0) else path62_0) else (if j < 142 then path62_0 else (if j < 145 then (if j < 143 then (if k < 72 then (if k < 52 then path62_2 else path62_0) else path62_0) else (if j < 144 then (if k < 72 then (if k < 68 then path62_3 else path62_0) else path62_0) else path62_0)) else (if j < 148 then path62_0 else (if j < 149 then (if k < 68 then (if k < 52 then path62_4 else path62_0) else path62_0) else (if k < 76 then (if k < 72 then path62_5 else path62_0) else path62_0))))))
theorem row62 : Row 62 := row_sound (s:=script62) (by decide +kernel)

end ElevenPilot.Short
