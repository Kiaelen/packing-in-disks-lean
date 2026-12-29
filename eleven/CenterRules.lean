module

public import RadialCert

@[expose] public section
namespace ElevenPilot

def schtestCenter : Scheme := ⟨3,
  (fun idx => match idx with | 0 => 124999 | 1 => 24999 | 2 => 152499 | _ => 0),
  (fun idx => match idx with | 0 => 599 | 1 => 260 | 2 => 141 | _ => 0)⟩

def kCenterClose : Rule := ⟨schtestCenter, 4901796, 0, 62500, 0, 200000, 251⟩
def kCenterAway : Rule := ⟨schtestCenter, 4901796, 562500, 8000000, 0, 200000, 75⟩

end ElevenPilot
