module
public import ShortCloseData
public import ShortMove
public import ShortLocal

@[expose] public section

/-! ## A short-sector estimate in the frame of the first inner square

Let e be the signed turn between the two inner squares relative to
a half turn, d the signed angle between the outer anchor and the
first inner square. Their sum is the parameter p independent of that
first square. Two linear combinations of the separating-axis constraints
control both ends of the angular interval used to locate the outer squares.
-/
namespace ElevenPilot.Short.Align
open Real Twelve Pressure StarterPanel
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

variable {Q S G : Square} {p e d : ℝ}

theorem Close.turn (c : Close G S p) : TurnNear S := ⟨c.v,c.v',c.w,c.w'⟩

theorem Close.anchor (c : Close G S p) : Wide.Anchor G :=
  ⟨by linarith only [c.gx], by linarith only [c.gy], by linarith only [c.gy']⟩

theorem Close.wide (c : Close G S p) : Wide.Turn S :=
  ⟨by linarith only [c.v], by linarith only [c.w],
   by linarith only [c.v'], by linarith only [c.w']⟩

theorem Close.range (c : Close G S p) : Local.Range G.b S.b :=
  ⟨by linarith only [c.gy], by linarith only [c.gy'],
   by linarith only [c.w], by linarith only [c.w']⟩

theorem Close.jump (c : Close G S p) (i : ℤ) : Close (ElevenPilot.jump G i) S p :=
  ⟨c.gx,c.gx',c.gy,c.gy',c.v,c.v',c.w,c.w',c.gap,c.low,c.high⟩

theorem Close.window (c : Close G S p) (base : Local.cost G.b S.b ≤ p) : Window G S p := by
  change lead G + tail S - 750/100000000 ≤ p at base
  have a : -(81/10000) ≤ lead G ∧ lead G ≤ 24/10000 := by
    unfold lead
    constructor <;> linarith only [c.gy,c.gy']
  have b : -(43/10000) ≤ tail S ∧ tail S ≤ 58/10000 := by
    unfold tail
    constructor <;> linarith only [c.w,c.w']
  refine ⟨⟨by linarith only [c.gx], by linarith only [c.gx']⟩,
    ⟨by linarith only [c.gy], by linarith only [c.gy']⟩, c.turn, ⟨?_,?_⟩, ?_⟩
  · linarith only [base,a.1,b.1]
  · linarith only [c.gap,a.2,b.2]
  · linarith only [c.low,a.2]

structure Pin (G S Q : Square) (e d : ℝ) : Prop where
  x : |Q.a-52377/100000| ≤ 5/1000
  tilt : |e| ≤ 22/1000
  turn : |d| ≤ 26/1000
  lower : -(17/4000) ≤ -d + lead G
  upper : e - tail S ≤ 17/4000
  gap : (e - tail S) - (-d + lead G) ≤ 11/8000
  d_floor : -((e+d)+20*(G.a+S.a-2))/11 ≤ d
  e_floor : -rate*(G.a+S.a-2) ≤ e

theorem Pin.angles (k : Pin G S Q e d) (base : Local.cost G.b S.b ≤ p) (b : p=e+d) :
    |d-lead G| ≤ 426/100000 ∧ |e-tail S| ≤ 426/100000 := by
  change lead G + tail S - 750/100000000 ≤ p at base
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [k.lower,k.upper,b,base]

theorem pin (z : Boost.Ends Q S e) (k : Q.b < 45/100) (f : Close G S p)
    (base : Local.cost G.b S.b ≤ p) (t : d = Q.θ-G.θ) (b : p = e+d)
    (angle : (mirror S).θ = Q.θ+π+e)
    (sep : ∀ x, G.inside x → ¬Q.inside x)
    (sep' : ∀ x, Q.inside x → ¬(mirror S).inside x) : Pin G S Q e d := by
  have hw := f.window base
  obtain ⟨lx,ld⟩ := displacement z k hw t b sep
  have dd := demand z k f.turn angle sep'
  have eu : e ≤ (12*p+20*(G.a+S.a-2))/11 := by linarith only [dd,ld,b]
  have du : d ≤ p+rate*(G.a+S.a-2) := by
    linarith only [z.free,b,mul_le_mul_of_nonneg_left lx rate_pos.le]
  have eu' : e ≤ 11/1000 := by
    have r := f.high
    unfold tail at r
    linarith only [eu,r,f.w']
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,eu'.trans (by norm_num)⟩,
    abs_le.mpr ⟨?_,?_⟩,?_,?_,?_,?_,?_⟩
  · linarith only [dd,eu',f.v']
  · linarith only [lx,f.gx']
  · linarith only [du,hw.budget,b,hw.sum.1]
  · linarith only [eu',b,hw.sum.1]
  · linarith only [du,hw.budget]
  · linarith only [du,f.low]
  · linarith only [eu,f.high]
  · linarith only [b,f.gap]
  · linarith only [eu,b]
  · linarith only [du,b]

end
end ElevenPilot.Short.Align
