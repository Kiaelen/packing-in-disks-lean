module
public import ShortWide
public import ShortSeamsTiles
public import ShortSeamsPaths

@[expose] public section

/-! ## An additional price at two competing orientations

The lower bound uses only Y and w, the same coordinates as the
global estimate. The validity domain is narrower. On the common
domain either lower bound can be used, and hence also their maximum.
-/
namespace ElevenPilot.Short.Seams
open Real Twelve Pressure
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16384

def incoming (y : ℝ) :=
  min (max (84/100*y-3363/10000) (96/100*y-393/1000)) (653/1000*y-22415/100000)
def outgoing (w : ℝ) := min (164/100*w-8808/10000) (127/100*w-686032/1000000)
def cost (y w : ℝ) := incoming y+outgoing w-48/100000

structure Range (y w : ℝ) : Prop where
  a : 29/100≤y
  b : y≤625/1000
  c : 47/100≤w
  d : w≤56/100

variable {A B C T q t u : Square} {O : Fin 8 → Square} {s : ℝ}

theorem incoming_eq (q : Square) : fareA q=incoming q.b := by
  unfold fareA Profile.triple Price.rate Price.plane localX localY incoming
  push_cast
  congr 1
  · congr 1 <;> ring
  · ring

theorem outgoing_eq (q : Square) : fareD q=outgoing q.a := by
  unfold fareD Price.rate Price.plane localX localY outgoing
  push_cast
  congr 1 <;> ring

theorem bound (h : Narrow.Sector A B C T) (ax : 13/10≤A.a) (t : EndRange T)
    (z : Range A.b T.a) : cost A.b T.a ≤ T.θ-A.θ-π/2 := by
  have low := Profile.chain (bias:=16000) h ax
    (by norm_num [localY]; linarith only [z.a])
    (by norm_num [localY]; linarith only [z.b])
    (by norm_num [localX]; linarith only [z.c])
    (by norm_num [localX]; linarith only [z.d]) t
    aSpan0_11 bSpan0_48 cSpan0_38 dSpan0_6 abValid bcValid ctValid
  rw [incoming_eq,outgoing_eq] at low
  unfold cost
  push_cast at low
  linarith only [low]

theorem direct (h : ThreeCore q t u O s 2 3 3) (hs : s≤(221386685/10^8)^2)
    {c : Bool} (ha : Wide.Anchor (O 7)) (ht : Wide.Turn (face (mirror t) c))
    (z : Range (O 7).b (face (mirror t) c).b) :
    cost (O 7).b (face (mirror t) c).b ≤ t.θ+axis c-(O 7).θ+π := by
  have lo := bound (short_path h hs (c:=c) (by linarith only [ht.y])) ha.x
    (Wide.ranges ht) (by rw [frame_x];exact z)
  rw [frame_x,frame_angle] at lo
  simp only [jump,Int.cast_neg,Int.cast_one] at lo
  linarith only [lo]

theorem reverse (h : ThreeCore q t u O s 2 3 3) (hs : s≤(221386685/10^8)^2)
    {b : Bool} (ha : Wide.Anchor (mirror (O 2))) (ht : Wide.Turn (face q b))
    (z : Range (mirror (O 2)).b (face q b).b) :
    cost (mirror (O 2)).b (face q b).b ≤ -q.θ+axis b+(O 2).θ-π := by
  have hm : mirror (mirror q)=q := by simp [mirror]
  have ht' : Wide.Turn (face (mirror (mirror q)) b) := by rwa [hm]
  have lo := bound (short_reverse h hs (b:=b) (by linarith only [ht.y])) ha.x
    (Wide.ranges ht') (by rw [frame_x,hm];exact z)
  rw [frame_x,hm,frame_angle] at lo
  change _ ≤ -q.θ+axis b-π/2- -(O 2).θ-π/2 at lo
  linarith only [lo]

end
end ElevenPilot.Short.Seams
