module
public import ShortStep
public import Pressure224
@[expose] public section

/-!
# Nominal and exceptional faces in the 224 configuration

The two gaps of length two have the middle anchor in common. All
three anchors may use their nominal faces, or one end anchor may
have a smaller signed transverse coordinate. The latter alternative
retains the angle between that face and the opposite end anchor.
-/
namespace ElevenPilot.Badge
open Real Twelve Twelve.Three Mesh Short Pressure
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

def flip (w : Chart) : Chart :=
  ⟨reflect w.u,reflect w.t,reflect w.q,w.tu,w.qt,w.uq⟩

def easy (x y : Cell) (l : Limits) : Bool :=
  signed x && signed (reflect y) && good x && good (reflect y) && aligned x (reflect y) l

def lower (x : Cell) : Bool := decide (30000 ≤ (spot x).a)

def opposite (x : Cell) : Bool := decide (mode x = !mode (reflect x))

def waypoint (w : Chart) : Bool :=
  let a := axisTicks (reflect w.t)
  let c := axisTicks (reflect w.u)
  easy w.t w.u w.tu && lower w.t && lower (reflect w.u) &&
  signed (reflect w.t) && good (reflect w.t) && lower (reflect w.t) &&
  opposite w.t &&
  decide (45000 ≤ w.q.a ∧ -20000 ≤ w.q.b ∧ w.q.d ≤ 30000 ∧
     -46080 ≤ w.qt.l+a-184320 ∧ w.qt.u+a-184320 ≤ 23040) &&
  (decide (55000 ≤ w.q.a ∨ w.q.d ≤ 6000) ||
   (signed w.u && opposite w.u && good w.u && lower w.u &&
    decide (-30720 ≤ 92160+c-w.uq.u ∧ 92160+c-w.uq.l ≤ 30720)))

def done (w : Chart) : Bool :=
  (easy w.q w.t w.qt && easy w.t w.u w.tu) || waypoint w || waypoint (flip w)

noncomputable section
variable {q t u : Square} {w : Chart}

structure Preferred (q t u : Square) (b c : Bool) : Prop where
  first : Tight (face (mirror t) b)
  first_low : 3/10 ≤ (face (mirror t) b).a
  second : Tight (face t (!b))
  second_low : 3/10 ≤ (face t (!b)).a
  third : Tight (face (mirror u) c)
  third_low : 3/10 ≤ (face (mirror u) c).a
  other : |u.θ-t.θ+axis (!b)+axis c-π| ≤ π/4
  x : 45/100 ≤ q.a
  y : -(1/5) ≤ q.b
  Y : q.b ≤ 3/10
  left : -(π/4) ≤ t.θ-q.θ+axis b-π
  right : t.θ-q.θ+axis b-π ≤ π/8
  cross : q.a < 55/100 → 6/100 < q.b → Tight (face u (!c)) ∧
    3/10 ≤ (face u (!c)).a ∧ |u.θ-q.θ+axis c-3*π/2| ≤ π/6

def Result (q t u : Square) : Prop :=
  Pressure.Priced q t ∧ Pressure.Priced t u ∨
  (∃ b c, Preferred q t u b c) ∨ ∃ b c, Preferred (mirror u) (mirror t) (mirror q) b c

theorem flip_contains (h : w.Contains q t u) :
    (flip w).Contains (mirror u) (mirror t) (mirror q) := by
  obtain ⟨x,y,z,a,b,c⟩ := h
  refine ⟨fits_mirror z,fits_mirror y,fits_mirror x,?_,?_,?_⟩
  · simpa only [flip,mirror,neg_sub_neg] using b
  · simpa only [flip,mirror,neg_sub_neg] using a
  · change w.uq.holds (-u.θ+2*π- -q.θ)
    rwa [show -u.θ+2*π- -q.θ=q.θ+2*π-u.θ by ring]

private theorem low {v : Cell} (hw : Fits v q) (hl : lower v = true) :
    3/10 ≤ (Orient v q).a := by
  rw [lower,decide_eq_true_eq] at hl
  have h := Int.cast_le (R:=ℝ) |>.mpr hl
  push_cast at h
  linarith only [(spot_fit hw).1,h]

private theorem base {x y : Cell} {l : Limits}
    (hq : InnerBounds q) (ht : InnerBounds t)
    (hx : Fits x q) (hy : Fits y t) (ha : l.holds (t.θ-q.θ)) (he : easy x y l = true) :
    Ready x q ∧ Ready (reflect y) (mirror t) ∧
    |t.θ-q.θ+axis (mode x)+axis (mode (reflect y))-π| ≤ π/4 := by
  simp only [easy,Bool.and_eq_true] at he
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,f⟩ := he
  have hp := ready_of_good hq hx a c
  have hr := ready_of_good (bounds_mirror ht) (fits_mirror hy) b d
  exact ⟨hp,hr,angle_of_aligned hx (fits_mirror hy) hp hr ha f⟩

theorem waypoint_sound (ht : InnerBounds t) (hu : InnerBounds u)
    (hw : w.Contains q t u) (he : waypoint w = true) :
    ∃ b c, Preferred q t u b c := by
  simp only [waypoint,opposite,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h,k⟩,l⟩,m⟩,n⟩,p⟩,e⟩,a,b,c,d,f⟩,g⟩ := he
  obtain ⟨x,y,z,r,s,j⟩ := hw
  obtain ⟨h₁,h₂,h₃⟩ := base ht hu y z s h
  refine ⟨mode (reflect w.t),mode (reflect w.u),ready_of_good (bounds_mirror ht) (fits_mirror y) m n,
    low (fits_mirror y) p,?_,?_,h₂,low (fits_mirror z) l,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [←e]; exact h₁
  · rw [←e]; exact low y k
  · rw [←e]; exact h₃
  · have hv := Int.cast_le (R:=ℝ) |>.mpr a
    push_cast at hv
    linarith only [hv,x.1]
  · have hv := Int.cast_le (R:=ℝ) |>.mpr b
    push_cast at hv
    linarith only [hv,x.2.1]
  · have hv := Int.cast_le (R:=ℝ) |>.mpr c
    push_cast at hv
    linarith only [hv,x.2.2.2]
  · have hv := mul_le_mul_of_nonneg_right (Int.cast_le (R:=ℝ) |>.mpr d) turnUnit_pos.le
    push_cast at hv
    linarith only [hv,r.1,add_axis (reflect w.t),circle]
  · have hv := mul_le_mul_of_nonneg_right (Int.cast_le (R:=ℝ) |>.mpr f) turnUnit_pos.le
    push_cast at hv
    linarith only [hv,r.2,add_axis (reflect w.t),circle]
  · intro hw hy
    rcases g with (g|g)|⟨⟨⟨⟨g₁,g₂⟩,g₃⟩,g₄⟩,g₅,g₆⟩
    · have hv := Int.cast_le (R:=ℝ) |>.mpr g
      push_cast at hv
      linarith only [hw,hv,x.1]
    · have hv := Int.cast_le (R:=ℝ) |>.mpr g
      push_cast at hv
      linarith only [hy,hv,x.2.2.2]
    rw [←g₂]
    refine ⟨ready_of_good hu z g₁ g₃,low z g₄,abs_le.mpr ⟨?_,?_⟩⟩
    · have hv := mul_le_mul_of_nonneg_right (Int.cast_le (R:=ℝ) |>.mpr g₅) turnUnit_pos.le
      push_cast at hv
      linarith only [hv,j.2,add_axis (reflect w.u),circle]
    · have hv := mul_le_mul_of_nonneg_right (Int.cast_le (R:=ℝ) |>.mpr g₆) turnUnit_pos.le
      push_cast at hv
      linarith only [hv,j.1,add_axis (reflect w.u),circle]

theorem done_sound (hq : InnerBounds q) (ht : InnerBounds t) (hu : InnerBounds u)
    (hw : w.Contains q t u) (he : done w = true) : Result q t u := by
  simp only [done,Bool.or_eq_true,Bool.and_eq_true] at he
  rcases he with (⟨a,b⟩|h)|h
  · obtain ⟨x,y,z,d,e,_⟩ := hw
    exact .inl ⟨⟨_,_,base hq ht x y d a⟩,⟨_,_,base ht hu y z e b⟩⟩
  · exact .inr (.inl (waypoint_sound ht hu hw h))
  · exact .inr (.inr (waypoint_sound (bounds_mirror ht) (bounds_mirror hq) (flip_contains hw) h))

end
end ElevenPilot.Badge
