module
public import ClearingHull
@[expose] public section

/-! ## Valid polygon normals

The two nonlinear tests are a supporting half-plane of the disk of
corners and a lower bound obtained from the radius of a center.
Angular coordinates are in millionths of a radian. -/
namespace ElevenPilot.Clearing
open Real Twelve Short
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

structure Bin where
  x : ℤ
  y : ℤ
  t : ℤ
  X : ℤ
  Y : ℤ
  T : ℤ

def rot (q : Square) (o : ℝ) := 1000000*(q.θ-o)

structure Bin.Contains (B : Bin) (q : Square) (o : ℝ) : Prop where
  x : B.x ≤ localX q
  y : B.y ≤ localY q
  t : B.t ≤ rot q o
  X : localX q ≤ B.X
  Y : localY q ≤ B.Y
  T : rot q o ≤ B.T

structure Ground (N : ℤ) (V : List Ray) (q : Square) : Prop where
  positive : 0 < localX q
  wall : 10000*((|localX q|+500000)^2 + (|localY q|+500000)^2) ≤ (221386685:ℝ)^2
  radius : (N:ℝ)^2 ≤ (localX q)^2+(localY q)^2
  rays : ∀ r∈V, r.holds (localX q) (localY q)

def Ray.disk (r : Ray) : Bool :=
  let Z := r.z+500000*(|r.x|+|r.y|)
  decide (0 ≤ Z ∧ (r.x^2+r.y^2)*221386685^2 ≤ 10000*Z^2)

def Ray.chordVal (r : Ray) (y : ℤ) := (r.y*y-r.z)^2+r.x^2*y^2

def Ray.chord (r : Ray) (N : ℤ) (B : Bin) : Bool :=
  decide (r.x < 0 ∧ r.chordVal B.y ≤ r.x^2*N^2 ∧ r.chordVal B.Y ≤ r.x^2*N^2)

def Ray.eqv (r u : Ray) : Bool := decide (r.x=u.x ∧ r.y=u.y ∧ r.z=u.z)

def Ray.valid (r : Ray) (N : ℤ) (V : List Ray) (B : Bin) : Bool :=
  decide (r.y=0 ∧ ((r.x=1 ∧ B.X ≤ r.z) ∨ (r.x= -1 ∧ -B.x ≤ r.z))) ||
    V.any (r.eqv ·) || r.disk || r.chord N B

variable {r : Ray} {N : ℤ} {V : List Ray} {B : Bin} {q : Square} {o : ℝ}

private theorem cs_disk {x y a b z : ℝ} (ha : 0 ≤ z)
    (hm : 10000*((|x|+500000)^2+(|y|+500000)^2) ≤ (221386685:ℝ)^2)
    (hd : (a^2+b^2)*221386685^2 ≤ 10000*z^2) :
    a*x+b*y+500000*(|a|+|b|) ≤ z := by
  have ht : (|a|^2+|b|^2)*221386685^2 ≤ 10000*z^2 := by rw [sq_abs,sq_abs]; exact hd
  have t : (|a| * (|x|+500000)+|b| * (|y|+500000))^2 ≤ z^2 := by
    linarith only [ht,mul_le_mul_of_nonneg_left hm (show 0 ≤ |a|^2+|b|^2 by positivity),
      sq_nonneg (|a| * (|y|+500000)-|b| * (|x|+500000))]
  have w := le_of_sq_le_sq t ha
  have u := le_abs_self (a*x)
  have v := le_abs_self (b*y)
  rw [abs_mul] at u v
  linarith only [u,v,w]

theorem Ray.disk_sound (h : Ground N V q) (hd : r.disk=true) :
    r.holds (localX q) (localY q) := by
  unfold disk at hd
  dsimp only at hd
  obtain ⟨f,g⟩ := of_decide_eq_true hd
  have a := Int.cast_nonneg (R:=ℝ) f
  have b := Int.cast_le (R:=ℝ) |>.mpr g
  push_cast at a b
  have g' : ((r.x:ℝ)^2+(r.y:ℝ)^2)*221386685^2 ≤
      10000*((r.z:ℝ)+500000*(|(r.x:ℝ)|+|(r.y:ℝ)|))^2 := by norm_num; linarith only [b]
  unfold holds
  linarith only [cs_disk a h.wall g']

private theorem chord_sound_aux {x y l h a b z n : ℝ} (hx : 0 < x)
    (hn : n^2 ≤ x^2+y^2) (ha : a < 0) (hl : l ≤ y) (hh : y ≤ h)
    (f : (b*l-z)^2+a^2*l^2 ≤ a^2*n^2)
    (g : (b*h-z)^2+a^2*h^2 ≤ a^2*n^2) :
    a*x+b*y ≤ z := by
  have u : (b*y-z)^2+a^2*y^2 ≤ a^2*n^2 := by
    rcases le_total 0 ((b^2+a^2)*y-b*z) with ht|ht
    · linarith only [g,mul_nonneg ht (sub_nonneg.mpr hh),
        mul_nonneg (show 0≤b^2+a^2 by positivity) (sq_nonneg (h-y))]
    · linarith only [f,mul_nonpos_of_nonpos_of_nonneg ht (sub_nonneg.mpr hl),
        mul_nonneg (show 0≤b^2+a^2 by positivity) (sq_nonneg (l-y))]
  have h2 : (b*y-z)^2 ≤ (-a*x)^2 := by linarith only [u,mul_le_mul_of_nonneg_left hn (sq_nonneg a)]
  linarith only [le_of_sq_le_sq h2 (mul_nonneg (neg_nonneg.mpr ha.le) hx.le)]

theorem Ray.chord_sound (h : Ground N V q) (b : B.Contains q o)
    (hd : r.chord N B=true) : r.holds (localX q) (localY q) := by
  obtain ⟨u,v,w⟩ := of_decide_eq_true hd
  have a := Int.cast_le (R:=ℝ) |>.mpr v
  have c := Int.cast_le (R:=ℝ) |>.mpr w
  unfold chordVal at a c
  push_cast at a c
  exact chord_sound_aux h.positive h.radius (Int.cast_lt_zero.mpr u) b.y b.Y a c

theorem Ray.valid_sound (h : Ground N V q) (b : B.Contains q o)
    (hd : r.valid N V B=true) : r.holds (localX q) (localY q) := by
  simp only [valid,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at hd
  rcases hd with ((⟨e,f⟩|⟨u,hu,hu'⟩)|d)|c
  · unfold holds
    rcases f with ⟨f,g⟩|⟨f,g⟩
    · rw [e,f]
      simpa using b.X.trans (Int.cast_le.mpr g)
    · rw [e,f]
      have t := Int.cast_le (R:=ℝ) |>.mpr g
      push_cast at *
      linarith only [b.x,t]
  · have eq : r=u := by
      obtain ⟨a,f,g⟩ := of_decide_eq_true hu'
      cases r; cases u; congr
    exact eq.symm ▸ h.rays u hu
  · exact disk_sound h d
  exact chord_sound h b c

def Hull.valid (P : Hull) (N : ℤ) (V : List Ray) (B : Bin) :=
  P.check B.y B.Y && P.right.all (fun t => t.line.valid N V B) &&
    P.left.all (fun t => t.line.valid N V B)

theorem Hull.valid_sound {P : Hull} (h : Ground N V q) (b : B.Contains q o)
    (hd : P.valid N V B=true) : Holds P q := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true] at hd
  exact fits b.y b.Y (fun r hr => Ray.valid_sound h b (hd.1.2 r hr))
    (fun r hr => Ray.valid_sound h b (hd.2 r hr)) hd.1.1
end
end ElevenPilot.Clearing
