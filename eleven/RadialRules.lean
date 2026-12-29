module

public import RadialCert

@[expose] public section
namespace ElevenPilot

def schone : Scheme := ⟨10,
  (fun idx => match idx with | 0 => 122999 | 1 => 126999 | 2 => 130999 | 3 => 134999 | 4 => 138999 | 5 => 142999 | 6 => 146999 | 7 => 149999 | 8 => 157999 | 9 => 162999 | _ => 0),
  (fun idx => match idx with | 0 => 1504000000 | 1 => 2571000000 | 2 => 978000000 | 3 => 1084000000 | 4 => 1086000000 | 5 => 888000000 | 6 => 647000000 | 7 => 343000000 | 8 => 379000000 | 9 => 520000000 | _ => 0)⟩

def schtwo : Scheme := ⟨8,
  (fun idx => match idx with | 0 => 49999 | 1 => 52999 | 2 => 59999 | 3 => 69999 | 4 => 93999 | 5 => 109999 | 6 => 124999 | 7 => 129999 | _ => 0),
  (fun idx => match idx with | 0 => 38000000 | 1 => 141000000 | 2 => 126000000 | 3 => 138000000 | 4 => 56000000 | 5 => 67000000 | 6 => 299000000 | 7 => 134000000 | _ => 0)⟩

def schthree : Scheme := ⟨2,
  (fun idx => match idx with | 0 => 122999 | 1 => 133999 | _ => 0),
  (fun idx => match idx with | 0 => 46000000 | 1 => 954000000 | _ => 0)⟩

def kOuter : Rule := ⟨schone, 4901796, 1000000, 8000000, 0, 200000, 1111300000⟩
def kInner : Rule := ⟨schtwo, 4901796, 0, 1000000, 0, 200000, 143856000⟩
def kAny : Rule := ⟨schtwo, 4901796, 0, 8000000, 0, 200000, 47952000⟩
def kOuterStrong : Rule := ⟨schthree, 4901796, 1000000, 8000000, 0, 200000, 110400000⟩
def kLarge : Rule := ⟨schthree, 4901796, 0, 1000000, 84000, 200000, 117000000⟩

end ElevenPilot
