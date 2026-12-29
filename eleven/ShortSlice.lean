module
public import ShortPass

@[expose] public section

/-! ## Certified trapezoid covers of outer centers -/
namespace ElevenPilot.Short
open Real Twelve
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

structure Strip where
  y : ℤ
  z : ℤ
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def Strip.box (W : Strip) : Quad :=
  ⟨⟨W.a,W.y⟩,⟨W.b,W.z⟩,⟨W.c,W.y⟩,⟨W.d,W.z⟩⟩

def Strip.Has (W : Strip) (X Y : ℝ) : Prop :=
  ∃ l r : ℝ, 0 ≤ l ∧ 0 ≤ r ∧ l+r=1 ∧ Y=l*W.y+r*W.z ∧
    l*W.a+r*W.b ≤ X ∧ X ≤ l*W.c+r*W.d

structure Slice where
  span : Strip
  x₁ : ℤ
  x₂ : ℤ
  u : ℤ
  v : ℤ

def Slice.left (S : Slice) : Strip := {S.span with c:=S.x₁, d:=S.x₂}
def Slice.right (S : Slice) : Strip := {S.span with a:=S.x₁, b:=S.x₂}

theorem Strip.encloses {W : Strip} {X Y : ℝ} (h : W.Has X Y) : W.box.Fits X Y := by
  obtain ⟨l,r,hl,hr,hs,hy,hx,hz⟩ := h
  intro a b c k₁ k₂ k₃ k₄
  simp only [box] at k₁ k₂ k₃ k₄
  rw [hy]
  rcases le_total 0 a with h|h
  · linarith only [mul_le_mul_of_nonneg_left k₃ hl,mul_le_mul_of_nonneg_left k₄ hr,
      mul_le_mul_of_nonneg_left hz h,congrArg (fun v => v*c) hs]
  · linarith only [mul_le_mul_of_nonneg_left k₁ hl,mul_le_mul_of_nonneg_left k₂ hr,
      mul_le_mul_of_nonpos_left hx h,congrArg (fun v => v*c) hs]

theorem Slice.split {S : Slice} {X Y : ℝ} (h : S.span.Has X Y) :
    S.left.box.Fits X Y ∨ S.right.box.Fits X Y := by
  obtain ⟨l,r,hl,hr,hs,hy,hx,hz⟩ := h
  rcases le_total X (l*S.x₁+r*S.x₂) with t|t
  · exact Or.inl (Strip.encloses ⟨l,r,hl,hr,hs,hy,hx,t⟩)
  · exact Or.inr (Strip.encloses ⟨l,r,hl,hr,hs,hy,t,hz⟩)

theorem Strip.convex {W : Strip} {X Y : ℝ} (h : W.Has X Y) {P : ℝ → ℝ → Prop}
    (mix : ∀ x y u v l r : ℝ, 0≤l → 0≤r → l+r=1 → P x y → P u v →
      P (l*x+r*u) (l*y+r*v))
    (a : P W.a W.y) (b : P W.b W.z) (c : P W.c W.y) (d : P W.d W.z) :
    P X Y := by
  obtain ⟨l,r,hl,hr,hs,hy,hx,hz⟩ := h
  have p := mix _ _ _ _ _ _ hl hr hs a b
  have q := mix _ _ _ _ _ _ hl hr hs c d
  rw [←hy] at p q
  generalize l*(W.a:ℝ)+r*W.b=A at hx p
  generalize l*(W.c:ℝ)+r*W.d=B at hz q
  rcases (hx.trans hz).eq_or_lt with h|h
  · rwa [show X=A by linarith]
  have h' := sub_pos.mpr h
  have u := div_nonneg (sub_nonneg.mpr hz) h'.le
  have v := div_nonneg (sub_nonneg.mpr hx) h'.le
  have e : (B-X)/(B-A)+(X-A)/(B-A)=1 := by rw [←add_div,div_eq_iff h'.ne']; ring
  have w := mix _ _ _ _ _ _ u v e p q
  rw [←add_mul,e,one_mul] at w
  rwa [show (B-X)/(B-A)*A+(X-A)/(B-A)*B=X by field_simp; ring] at w

theorem weights {a b : ℤ} {Y : ℝ} (h : a < b) (hl : (a:ℝ)≤Y) (hr : Y≤b) :
    ∃ l r : ℝ, 0 ≤ l ∧ 0 ≤ r ∧ l+r=1 ∧ Y=l*a+r*b := by
  have d : (0:ℝ) < (b:ℝ)-a := sub_pos.mpr (Int.cast_lt.mpr h)
  refine ⟨((b:ℝ)-Y)/(b-a),(Y-a)/(b-a),div_nonneg (sub_nonneg.mpr hr) d.le,
    div_nonneg (sub_nonneg.mpr hl) d.le,?_,?_⟩
  · rw [←add_div,div_eq_iff d.ne']
    ring
  · field_simp
    ring

theorem box_fits {a b c d : ℤ} {X Y : ℝ} (h : a < b)
    (hl : (a:ℝ)≤Y) (hr : Y≤b) (hx : (c:ℝ)≤X) (hu : X≤d) :
    (Strip.mk a b c c d d).box.Fits X Y := by
  obtain ⟨l,r,hl,hr,hs,hy⟩ := weights h hl hr
  refine Strip.encloses ⟨l,r,hl,hr,hs,hy,?_,?_⟩
  · change l*c+r*c≤X
    rwa [←add_mul,hs,one_mul]
  · change X≤l*d+r*d
    rwa [←add_mul,hs,one_mul]

def inWall (q : Square) :=
  (q.a+1/2)^2+(|q.b|+1/2)^2 ≤ (221386685/100000000:ℝ)^2

def upperCheck (W : Strip) (u v : ℤ) : Bool :=
  decide (0<u ∧ 0≤v ∧ 10000*(u^2+v^2)≤221386685^2 ∧
    221386685^2≤10000*(u*(W.c+500000)+v*(|W.y|+500000)) ∧
    221386685^2≤10000*(u*(W.d+500000)+v*(|W.z|+500000)) ∧
    (0≤W.y ∨ W.z≤0) ∧ W.y<W.z)

def lowerCheck (W : Strip) : Bool :=
  decide ((W.a≤W.y ∧ W.b≤W.z) ∨ (W.a≤ -W.y ∧ W.b≤ -W.z) ∨
    (W.a^2+W.y^2≤1000000^2 ∧ W.b^2+W.z^2≤1000000^2))

private theorem radial_mix {x y a b l r : ℝ}
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hs : l+r=1)
    (h₁ : a^2+x^2≤1000000000000) (h₂ : b^2+y^2≤1000000000000) :
    (l*a+r*b)^2+(l*x+r*y)^2 ≤ 1000000^2 := by
  rw [show l=1-r by linarith]
  have h : 0 ≤ 1-r := by linarith
  linarith only [mul_le_mul_of_nonneg_left h₁ h,mul_le_mul_of_nonneg_left h₂ hr,
    mul_nonneg (mul_nonneg h hr) (sq_nonneg (a-b)),
    mul_nonneg (mul_nonneg h hr) (sq_nonneg (x-y))]

theorem lower_bound {q : Square} {W : Strip} {l r : ℝ}
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hs : l+r=1) (hy : localY q=l*W.y+r*W.z)
    (hn : Normalized q) (ho : ¬Inner q) (h : lowerCheck W = true) :
    l*W.a+r*W.b ≤ localX q := by
  have hx : |localY q| ≤ localX q := by
    unfold localX localY
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1000000)]
    exact mul_le_mul_of_nonneg_left hn.folded (by norm_num)
  rw [lowerCheck,decide_eq_true_eq] at h
  rcases h with h|h|h
  · linarith only [(abs_le.mp hx).2,hy,
      mul_le_mul_of_nonneg_left (Int.cast_le (R:=ℝ) |>.mpr h.1) hl,
      mul_le_mul_of_nonneg_left (Int.cast_le (R:=ℝ) |>.mpr h.2) hr]
  · have a := Int.cast_le (R:=ℝ) |>.mpr h.1
    have b := Int.cast_le (R:=ℝ) |>.mpr h.2
    push_cast at a b
    linarith only [(abs_le.mp hx).1,hy,mul_le_mul_of_nonneg_left a hl,
      mul_le_mul_of_nonneg_left b hr]
  · have a := Int.cast_le (R:=ℝ) |>.mpr h.1
    have b := Int.cast_le (R:=ℝ) |>.mpr h.2
    push_cast at a b
    have e := radial_mix hl hr hs a b
    rw [←hy] at e
    have k : 1000000^2 ≤ localX q^2+localY q^2 := by
      unfold localX localY
      have f : 1 ≤ q.a^2+q.b^2 := le_of_not_gt ho
      linarith only [f]
    exact le_of_sq_le_sq (by linarith only [e,k]) ((abs_nonneg _).trans hx)

theorem upper_bound {q : Square} {W : Strip} {u v : ℤ} {l r : ℝ}
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hs : l+r=1) (hy : localY q=l*W.y+r*W.z)
    (hw : inWall q) (h : upperCheck W u v = true) :
    localX q ≤ l*W.c+r*W.d := by
  rw [upperCheck,decide_eq_true_eq] at h
  obtain ⟨hu,hv,hh,hc,hd,hz,hlt⟩ := h
  have hp : (0:ℝ)<u := Int.cast_pos.mpr hu
  have k := Int.cast_le (R:=ℝ) |>.mpr hh
  have hc' := Int.cast_le (R:=ℝ) |>.mpr hc
  have hd' := Int.cast_le (R:=ℝ) |>.mpr hd
  push_cast at k hc' hd'
  have m : 10000*((localX q+500000)^2+(|localY q|+500000)^2) ≤ 221386685^2 := by
    unfold localX localY
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1000000)]
    unfold inWall at hw
    linarith only [hw]
  have b : 10000*((u:ℝ)*(localX q+500000)+v*(|localY q|+500000))≤221386685^2 := by
    linarith only [k,m,sq_nonneg ((u:ℝ)-localX q-500000),sq_nonneg ((v:ℝ)-|localY q|-500000)]
  have e : |localY q|=l*|(W.y:ℝ)|+r*|(W.z:ℝ)| := by
    rw [hy]
    rcases hz with h|h
    · have hy' := Int.cast_nonneg (R:=ℝ) h
      have hz' := Int.cast_nonneg (R:=ℝ) (h.trans hlt.le)
      rw [abs_of_nonneg hy',abs_of_nonneg hz',abs_of_nonneg (by positivity)]
    · have hy' := (Int.cast_nonpos (R:=ℝ)).mpr (hlt.le.trans h)
      have hz' := (Int.cast_nonpos (R:=ℝ)).mpr h
      rw [abs_of_nonpos hy',abs_of_nonpos hz',abs_of_nonpos
        (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hl hy') (mul_nonpos_of_nonneg_of_nonpos hr hz'))]
      ring
  rw [e] at b
  apply le_of_mul_le_mul_left _ hp
  linarith only [b,hs,mul_le_mul_of_nonneg_left hc' hl,mul_le_mul_of_nonneg_left hd' hr,
    congrArg (fun t : ℝ => t*u) hs,congrArg (fun t : ℝ => t*v) hs]

def Slice.check (S : Slice) : Bool := lowerCheck S.span && upperCheck S.span S.u S.v

theorem Slice.cover {q : Square} {S : Slice} (hn : Normalized q) (ho : ¬Inner q)
    (hw : inWall q) (hl : (S.span.y:ℝ)≤localY q) (hr : localY q≤S.span.z)
    (ok : S.check=true) : S.left.Has (localX q) (localY q) ∨
      S.right.Has (localX q) (localY q) := by
  rw [check,Bool.and_eq_true] at ok
  have h := ok.2
  rw [upperCheck,decide_eq_true_eq] at h
  obtain ⟨l,r,a,b,c,e⟩ := weights h.2.2.2.2.2.2 hl hr
  rcases le_total (localX q) (l*S.x₁+r*S.x₂) with t|t
  · exact Or.inl ⟨l,r,a,b,c,e,lower_bound a b c e hn ho ok.1,t⟩
  · exact Or.inr ⟨l,r,a,b,c,e,t,upper_bound a b c e hw ok.2⟩

theorem range_outer {q : Square} (hn : Normalized q) (hw : inWall q) :
    -1066000≤localY q ∧ localY q≤1066000 := by
  suffices |q.b|≤1066/1000 by
    unfold localY
    exact ⟨by linarith [(abs_le.mp this).1],by linarith [(abs_le.mp this).2]⟩
  unfold inWall at hw
  by_contra! h
  have x := hn.folded
  nlinarith only [hw,h,x,sq_nonneg (q.a-1066/1000),sq_nonneg (|q.b|-1066/1000)]

end
end ElevenPilot.Short
