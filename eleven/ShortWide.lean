module
public import ShortWideTiles
public import ShortWidePaths
public import ShortCore

@[expose] public section

/-! ## Global two-piece lower prices for the short sector

The functions of Y and w depend on one coordinate at each end.
These inequalities do not assume proximity to an extremal placement.
-/
namespace ElevenPilot.Short.Wide
open Real Twelve Pressure
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16384

def incoming (y : ℝ) := min (94/100*y) (6/10*y+1394/10000)
def outgoing (w : ℝ) := min (275/100*w-173210593/10^8) (13409/10000*w-109801093/10^8)
def cost (y w : ℝ) := incoming y+outgoing w-48/100000

structure Anchor (q : Square) : Prop where
  x : 13/10≤q.a
  y : 12/100≤q.b
  z : q.b≤77/100

structure Turn (u : Square) : Prop where
  x : 32/100≤u.a
  y : 34/100≤u.b
  X : u.a≤658/1000
  Y : u.b≤658/1000

variable {A B C T q t u : Square} {O : Fin 8 → Square} {s : ℝ}

theorem incoming_eq (q : Square) : fareA q=incoming q.b := by
  unfold fareA Price.rate Price.plane localX localY incoming
  push_cast
  congr 1 <;> ring

theorem outgoing_eq (q : Square) : fareD q=outgoing q.a := by
  unfold fareD Price.rate Price.plane localX localY outgoing
  push_cast
  congr 1 <;> ring

theorem bound (h : Narrow.Sector A B C T) (a : Anchor A) (t : EndRange T) :
    cost A.b T.a ≤ T.θ-A.θ-π/2 := by
  have low := Profile.chain (bias:=16000) h a.x
    (by norm_num [localY]; linarith only [a.y])
    (by norm_num [localY]; linarith only [a.z])
    (by norm_num [localX]; linarith only [t.a])
    (by norm_num [localX]; linarith only [t.b]) t
    aSpan0_7 bSpan0_52 cSpan0_40 dSpan0_6 abValid bcValid ctValid
  rw [incoming_eq,outgoing_eq] at low
  unfold cost
  push_cast at low
  linarith only [low]

theorem ranges {c : Bool} (f : Turn (face (mirror t) c)) : EndRange (finalFrame t c) := by
  exact ⟨by rw [frame_x];exact f.y,by rw [frame_x];exact f.Y,
    by rw [frame_y];exact f.x,by rw [frame_y];exact f.X⟩

theorem direct (h : ThreeCore q t u O s 2 3 3) (hs : s≤(221386685/10^8)^2)
    {c : Bool} (ha : Anchor (O 7)) (ht : Turn (face (mirror t) c)) :
    cost (O 7).b (face (mirror t) c).b ≤ t.θ+axis c-(O 7).θ+π := by
  have lo := bound (short_path h hs (c:=c) (by linarith only [ht.y]))
    (show Anchor (jump (O 7) (-1)) from ⟨ha.x,ha.y,ha.z⟩) (ranges ht)
  rw [frame_x,frame_angle] at lo
  simp only [jump,Int.cast_neg,Int.cast_one] at lo
  linarith only [lo]

theorem reverse (h : ThreeCore q t u O s 2 3 3) (hs : s≤(221386685/10^8)^2)
    {b : Bool} (ha : Anchor (mirror (O 2))) (ht : Turn (face q b)) :
    cost (mirror (O 2)).b (face q b).b ≤ -q.θ+axis b+(O 2).θ-π := by
  have hm : mirror (mirror q)=q := by simp [mirror]
  have ht' : Turn (face (mirror (mirror q)) b) := by rwa [hm]
  have lo := bound (short_reverse h hs (b:=b) (by linarith only [ht.y])) ha (ranges ht')
  rw [frame_x,hm,frame_angle] at lo
  change _ ≤ -q.θ+axis b-π/2- -(O 2).θ-π/2 at lo
  linarith only [lo]

end
end ElevenPilot.Short.Wide
