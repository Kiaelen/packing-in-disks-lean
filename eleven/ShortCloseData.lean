module
public import ShortOffsets

@[expose] public section
/-! ## Linear conditions for entering the final short chart

In the direct case G = O 7, S = face (mirror t) c and
p = t.θ + axis c − (O 7).θ + π. In the reverse case G = mirror (O 2),
S = face q b and p = −q.θ + axis b + (O 2).θ − π.
Only the local coordinates of G and S occur in the conditions.
-/
namespace ElevenPilot.Short.Align
open Twelve Real Pressure
noncomputable section

structure Close (G S : Square) (p : ℝ) : Prop where
  gx : 15225/10000 ≤ G.a
  gx' : G.a ≤ 15275/10000
  gy : 389/1000 ≤ G.b
  gy' : G.b ≤ 400/1000
  v : 474/1000 ≤ S.a
  v' : S.a ≤ 480/1000
  w : 537/1000 ≤ S.b
  w' : S.b ≤ 5445/10000
  gap : p-lead G-tail S ≤ 11/8000
  low : p+rate*(G.a+S.a-2)-lead G ≤ 17/4000
  high : (12*p+20*(G.a+S.a-2))/11-tail S ≤ 17/4000

end
end ElevenPilot.Short.Align
