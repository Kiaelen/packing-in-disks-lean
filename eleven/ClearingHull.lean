module
public import ShortPass
@[expose] public section

/-! ## A support-function certificate for a polygon

Rows of the certificate give outward normals and upper bounds. Between
each pair of successive normals we supply a point whose values for
*both* normals are at least as large as these bounds. Rounding the
intersection outwards is harmless. The two chains together cover the
circle of test directions. No numerical convex hull routine is trusted. -/
namespace ElevenPilot.Clearing
open Real Twelve Short
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

structure Ray where
  x : ℤ
  y : ℤ
  z : ℤ

def Ray.atPoint (r : Ray) (p : Vertex) := r.x*p.x+r.y*p.y
def Ray.holds (r : Ray) (X Y : ℝ) : Prop := (r.x:ℝ)*X+r.y*Y ≤ r.z
def Ray.det (a b : Ray) := a.x*b.y-a.y*b.x
def Ray.cross (a : Ray) (x y : ℝ) := (a.x:ℝ)*y-a.y*x

def Ray.corner (a b : Ray) (p : Vertex) : Bool :=
  decide (0 < a.det b ∧ a.z ≤ a.atPoint p ∧ b.z ≤ b.atPoint p)

theorem Ray.dominate {X Y x y : ℝ} {a b : Ray} {p : Vertex}
    (ha : a.holds X Y) (hb : b.holds X Y)
    (ok : a.corner b p=true) (hl : 0≤a.cross x y) (hr : b.cross x y≤0) :
    x*X+y*Y ≤ x*p.x+y*p.y := by
  obtain ⟨h1,h2,h3⟩ := of_decide_eq_true ok
  have e : (0:ℝ)<(a.det b:ℝ) := Int.cast_pos.mpr h1
  have f := ha.trans (Int.cast_le (R:=ℝ) |>.mpr h2)
  have g := hb.trans (Int.cast_le (R:=ℝ) |>.mpr h3)
  unfold atPoint at f g
  push_cast at f g
  apply le_of_mul_le_mul_left _ e
  unfold det
  push_cast
  unfold cross at hl hr
  linarith only [mul_le_mul_of_nonneg_left f (neg_nonneg.mpr hr),
    mul_le_mul_of_nonneg_left g hl]

structure Rib where
  line : Ray
  point : Vertex

def ribs (a b : Ray) : List Rib → Vertex → Bool
  | [], p => a.corner b p
  | u :: l, p => a.corner u.line u.point && ribs u.line b l p

def holdsAll (L : List Rib) (X Y : ℝ) := ∀ r ∈ L, r.line.holds X Y

theorem ribs_dominate {X Y x y : ℝ} {a b : Ray} {p : Vertex} {L : List Rib}
    (ha : a.holds X Y) (hb : b.holds X Y) (hr : holdsAll L X Y)
    (ok : ribs a b L p=true) (hl : 0≤a.cross x y) (hu : b.cross x y≤0) :
    ∃ v : Vertex, (v=p ∨ ∃ r ∈ L, v=r.point) ∧ x*X+y*Y ≤ x*v.x+y*v.y := by
  induction L generalizing a with
  | nil => exact ⟨p, Or.inl rfl, Ray.dominate ha hb ok hl hu⟩
  | cons r l ih =>
    rw [ribs,Bool.and_eq_true] at ok
    have h := hr r (.head _)
    rcases le_total (r.line.cross x y) 0 with h0|h0
    · exact ⟨r.point, Or.inr ⟨r,.head _,rfl⟩, Ray.dominate ha h ok.1 hl h0⟩
    · obtain ⟨v, hv, hm⟩ := ih h (fun t ht => hr t (.tail _ ht)) ok.2 h0
      refine ⟨v, ?_, hm⟩
      rcases hv with e|⟨t,ht,he⟩
      · exact Or.inl e
      exact Or.inr ⟨t,.tail _ ht,he⟩

structure Hull where
  right : List Rib
  lastR : Vertex
  left : List Rib
  lastL : Vertex

def down (y : ℤ) : Ray := ⟨0,-1,-y⟩
def up (y : ℤ) : Ray := ⟨0,1,y⟩

def Hull.check (P : Hull) (l h : ℤ) : Bool :=
  ribs (down l) (up h) P.right P.lastR && ribs (up h) (down l) P.left P.lastL

def Hull.Fits (P : Hull) (X Y : ℝ) : Prop :=
  ∀ x y : ℝ, ∃ v : Vertex, (v=P.lastR ∨ v=P.lastL ∨ ∃ r ∈ P.right++P.left, v=r.point) ∧
    x*X+y*Y ≤ x*v.x+y*v.y

theorem Hull.fits {P : Hull} {X Y : ℝ} {l h : ℤ} (hl : (l:ℝ)≤Y) (hh : Y≤h)
    (hr : holdsAll P.right X Y) (he : holdsAll P.left X Y)
    (ok : P.check l h=true) : P.Fits X Y := by
  rw [check,Bool.and_eq_true] at ok
  have hd : (down l).holds X Y := by simpa [down,Ray.holds] using hl
  have hu : (up h).holds X Y := by simpa [up,Ray.holds] using hh
  intro x y
  rcases le_total 0 x with h0|h0
  · obtain ⟨v, hv, hm⟩ := ribs_dominate (x:=x) (y:=y) hd hu hr ok.1
      (by simpa [Ray.cross,down]) (by simpa [Ray.cross,up])
    refine ⟨v, ?_, hm⟩
    rcases hv with e|⟨r,hr',e⟩
    · exact Or.inl e
    exact Or.inr (Or.inr ⟨r,List.mem_append_left _ hr',e⟩)
  · obtain ⟨v, hv, hm⟩ := ribs_dominate (x:=x) (y:=y) hu hd he ok.2
      (by simpa [Ray.cross,up]) (by simpa [Ray.cross,down])
    refine ⟨v, Or.inr ?_, hm⟩
    rcases hv with e|⟨r,hr',e⟩
    · exact Or.inl e
    exact Or.inr ⟨r,List.mem_append_right _ hr',e⟩

def peakOf (f : Vertex → ℤ) (z : ℤ) : List Rib → ℤ
  | [] => z
  | r::l => max (f r.point) (peakOf f z l)

def Hull.peak (P : Hull) (f : Vertex → ℤ) :=
  max (peakOf f (f P.lastR) P.right) (peakOf f (f P.lastL) P.left)

theorem le_peakOf (f : Vertex → ℤ) (z : ℤ) (L : List Rib) :
    z ≤ peakOf f z L ∧ ∀ r ∈ L, f r.point ≤ peakOf f z L := by
  induction L with
  | nil => simp [peakOf]
  | cons r l ih =>
    rw [peakOf]
    refine ⟨ih.1.trans (le_max_right _ _),fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl|ht
    · exact le_max_left _ _
    exact (ih.2 t ht).trans (le_max_right _ _)

theorem Hull.Fits.bound {P : Hull} {X Y : ℝ} (h : P.Fits X Y)
    (f : ℝ → ℝ → ℝ) (g : Vertex → ℤ) (a b c : ℝ)
    (affine : ∀ x y, f x y = a*x+b*y+c)
    (cert : ∀ z : Vertex, f z.x z.y ≤ g z) : f X Y ≤ P.peak g := by
  obtain ⟨v,hv,e⟩ := h a b
  have h₁ := le_peakOf g (g P.lastR) P.right
  have h₂ := le_peakOf g (g P.lastL) P.left
  have vg : g v ≤ P.peak g := by
    unfold peak
    rcases hv with rfl|rfl|⟨r,hr,rfl⟩
    · exact h₁.1.trans (le_max_left _ _)
    · exact h₂.1.trans (le_max_right _ _)
    rcases List.mem_append.mp hr with hr|hr
    · exact (h₁.2 r hr).trans (le_max_left _ _)
    exact (h₂.2 r hr).trans (le_max_right _ _)
  refine le_trans ?_ ((cert v).trans (Int.cast_le.mpr vg))
  rw [affine,affine]
  exact add_le_add_left e c

def Holds (P : Hull) (q : Square) := P.Fits (localX q) (localY q)

end
end ElevenPilot.Clearing
