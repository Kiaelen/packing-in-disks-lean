module
public import EndpointDualCore

@[expose] public section
namespace ElevenPilot.EndpointDual
open Real
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def coord (v : Sample) (m : ℕ) := if m=0 then v.y else v.x
def other (v : Sample) (m : ℕ) := if m=0 then v.x else |v.y|

def magnitude (z w : ℤ) := max 0 (max z (-w))
def radiusTest (z w i j : ℤ) : Bool :=
  decide (0 ≤ i ∧ 0 ≤ j ∧ i^2+(max (-z) w)^2≤13330^2 ∧
    13330^2≤j^2+(magnitude z w)^2)

theorem radius_sound {v : Sample} {m : ℕ} {z w i j : ℤ}
    (hv : Valid v) (h₁ : (z:ℝ)≤coord v m) (h₂ : coord v m≤w)
    (h : radiusTest z w i j=true) : (i:ℝ)≤other v m ∧ other v m≤j := by
  have h₃ : other v m ^2 + |coord v m|^2 = 13330^2 := by
    unfold coord other
    split <;> simp only [sq_abs] <;> linarith only [hv.circle]
  have h₄ : 0≤other v m := by
    unfold other
    split
    · exact hv.xx
    · exact abs_nonneg _
  have lo : (magnitude z w:ℝ) ≤ |coord v m| := by
    unfold magnitude
    push_cast
    exact max_le (abs_nonneg _) (max_le (h₁.trans (le_abs_self _))
      ((neg_le_neg h₂).trans (neg_le_abs _)))
  have hi : |coord v m| ≤ (max (-z) w:ℤ) := by
    push_cast
    exact abs_le.mpr ⟨by linarith only [h₁,le_max_left (-(z:ℝ)) w],
      h₂.trans (le_max_right _ _)⟩
  obtain ⟨a,b,c,d⟩ := of_decide_eq_true h
  have b := Int.cast_nonneg (R:=ℝ) b
  have c := Int.cast_le (R:=ℝ) |>.mpr c
  have d := Int.cast_le (R:=ℝ) |>.mpr d
  have hn : (0:ℝ)≤magnitude z w := Int.cast_nonneg (le_max_left _ _)
  have hx := pow_le_pow_left₀ hn lo 2
  have hy := pow_le_pow_left₀ (abs_nonneg _) hi 2
  push_cast at c d hy
  constructor
  · by_contra! bad
    nlinarith only [h₃,h₄,c,hy,bad]
  · by_contra! bad
    nlinarith only [h₃,h₄,b,d,hx,bad]

def wallBase (m : ℕ) (z w : ℤ) :=
  if m=0 then max 0 (max z (10000-w)) else max 0 (z+10000)
def wallTest (m : ℕ) (z w k : ℤ) : Bool :=
  decide (0≤k ∧ 22140^2≤k^2+(wallBase m z w)^2)

private theorem wall_sound {x y : ℝ} {m : ℕ} {z w k : ℤ}
    (h : wallTest m z w k=true) (hy : (wallBase m z w:ℝ) ≤ y)
    (hw : x^2+y^2 ≤ 22140^2) : x ≤ k := by
  obtain ⟨a,b⟩ := of_decide_eq_true h
  have a := Int.cast_nonneg (R:=ℝ) a
  have b := Int.cast_le (R:=ℝ) |>.mpr b
  have hz : (0:ℝ)≤wallBase m z w := Int.cast_nonneg (by
    unfold wallBase
    split <;> exact le_max_left _ _)
  push_cast at b
  by_contra! bad
  nlinarith only [a,b,bad,hw,pow_le_pow_left₀ hz hy 2]

def rect (m : ℕ) (z w p q i j k : ℤ) : Bounds :=
  if m=0 then ⟨7070,k-5000,z-5000,w-5000,i,j,z,w,p,q⟩
  else if m=1 then ⟨z+5000,w+5000,i-5000,k-5000,z,w,i,j,p,q⟩
  else ⟨z-5000,w-5000,-8330,-5500,z,w,-j,0,p,q⟩

def leaf (m : ℕ) (z w p q i j k d : ℤ) : Bool :=
  decide (0≤p) && radiusTest z w i j && (decide (1<m) || wallTest m z w k) &&
  test m (rect m z w p q i j k) d

structure Here (v : Sample) (m : ℕ) (z w p q : ℤ) : Prop where
  a : (z:ℝ)≤coord v m
  b : coord v m≤w
  c : (p:ℝ)≤v.l
  d : v.l≤q

theorem leaf_sound {v : Sample} {m : ℕ} {z w p q i j k d : ℤ}
    (hv : Valid v) (hm : Contact v m) (inside : Here v m z w p q)
    (h : leaf m z w p q i j k d=true) : Goal v := by
  simp only [leaf,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp,rad⟩,wall⟩,t⟩ := h
  obtain ⟨hz,hw,hl,hu⟩ := inside
  have ro := radius_sound hv hz hw rad
  refine test_sound hv hm ?_ t
  by_cases h0 : m=0
  · have wall := wall.resolve_left (by omega)
    subst m
    change v.y=v.b+5000 at hm
    change (z:ℝ)≤v.y at hz
    change v.y≤w at hw
    change (i:ℝ)≤v.x ∧ v.x≤j at ro
    have h : (wallBase 0 z w:ℝ) ≤ |v.b|+5000 := by
      simp only [wallBase,↓reduceIte]
      push_cast
      exact max_le (by linarith only [abs_nonneg v.b]) (max_le
        (by linarith only [hz,hm,le_abs_self v.b]) (by linarith only [hw,hm,neg_le_abs v.b]))
    have hi := wall_sound wall h hv.wall
    simp only [rect,↓reduceIte]
    refine ⟨⟨hv.lo,?_⟩,⟨?_,?_⟩,ro,⟨hz,hw⟩,⟨hl,hu⟩,hp⟩
    all_goals push_cast; linarith only [hi,hz,hw,hm]
  simp only [Contact,coord,other,rect,h0,↓reduceIte] at hm ro hz hw ⊢
  by_cases h1 : m=1
  · have wall := wall.resolve_left (by omega)
    simp only [h1,↓reduceIte] at hm wall ⊢
    rw [abs_of_nonneg hm.2] at ro
    have h : (wallBase 1 z w:ℝ) ≤ v.a+5000 := by
      norm_num [wallBase]
      constructor <;> linarith only [hz,hm,hv.lo]
    have hi := wall_sound wall h (show (|v.b|+5000)^2+(v.a+5000)^2 ≤ 22140^2 by
      rw [add_comm]; exact hv.wall)
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨hz,hw⟩,ro,⟨hl,hu⟩,hp⟩
    all_goals push_cast; linarith only [hi,hz,hw,hm,ro,le_abs_self v.b,abs_le.mp hv.localY]
  simp only [h1,↓reduceIte] at hm ⊢
  have ha : v.a≤8330 := by nlinarith only [hm.1,hv.circle,sq_nonneg v.y,hv.xx]
  have hb : v.b≤-5500 := by
    by_contra! h
    nlinarith only [hm.2,h,ha,hv.lo,hv.radial]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨hz,hw⟩,⟨?_,?_⟩,⟨hl,hu⟩,hp⟩
  all_goals push_cast; linarith only [hz,hw,hm,ha,hb,abs_le.mp hv.bx,abs_le.mp hv.localY,abs_le.mp ro.2]

def branch (T : ℕ → ℕ) (m : ℕ) : ℕ → ℕ → ℤ → ℤ → ℤ → ℤ → Bool
  | 0,_,_,_,_,_ => false
  | h+1,n,z,w,p,q =>
    let e := T n
    if e &&& 1=0 then
      leaf m z w p q (.ofNat ((e >>> 1) &&& 32767)) (.ofNat ((e >>> 16) &&& 32767))
        (.ofNat ((e >>> 31) &&& 32767)) (.ofNat (e >>> 46))
    else if q-p≤w-z then
      let a := (z+w)/2
      branch T m h (n+1) z a p q && branch T m h (n+(e >>> 1)) a w p q
    else
      let a := (p+q)/2
      branch T m h (n+1) z w p a && branch T m h (n+(e >>> 1)) z w a q

theorem branch_sound {v : Sample} {m : ℕ} {z w p q : ℤ} {T : ℕ → ℕ} {h n : ℕ}
    (hv : Valid v) (hm : Contact v m) (inside : Here v m z w p q)
    (ok : branch T m h n z w p q=true) : Goal v := by
  induction h generalizing n z w p q with
  | zero => simp [branch] at ok
  | succ h ih =>
    simp only [branch] at ok
    split at ok
    · exact leaf_sound hv hm inside ok
    obtain ⟨a,b,c,d⟩ := inside
    split at ok
    · have h := (Bool.and_eq_true _ _).mp ok
      rcases le_total (coord v m) ((((z+w)/2:ℤ)):ℝ) with hz|hz
      · exact ih ⟨a,hz,c,d⟩ h.1
      · exact ih ⟨hz,b,c,d⟩ h.2
    · have h := (Bool.and_eq_true _ _).mp ok
      rcases le_total v.l ((((p+q)/2:ℤ)):ℝ) with hl|hl
      · exact ih ⟨a,b,c,hl⟩ h.1
      · exact ih ⟨a,b,hl,d⟩ h.2

def check (A B C : ℕ → ℕ) :=
  branch A 0 20 0 (-5700) 13330 0 15000 &&
  branch B 1 20 0 2070 11570 0 15000 &&
  branch C 2 20 0 12070 13330 0 15000

theorem check_sound {A B C : ℕ → ℕ} (ok : check A B C=true) {v : Sample}
    (hv : Valid v) (hc : Contact v 0 ∨ Contact v 1 ∨ Contact v 2) : Goal v := by
  simp only [check,Bool.and_eq_true] at ok
  rcases hc with h|h|h
  · refine branch_sound hv h ?_ ok.1.1
    change v.y=v.b+5000 at h
    constructor <;> norm_num [coord]
    · linarith only [h,hv.bl]
    · nlinarith only [hv.circle,sq_nonneg v.x]
    · exact hv.ll
    · exact hv.lu
  · refine branch_sound hv h ?_ ok.1.2
    change v.x=v.a-5000 ∧ 0≤v.y at h
    constructor <;> norm_num [coord] <;> linarith only [h,hv.lo,hv.hi,hv.ll,hv.lu]
  · refine branch_sound hv h ?_ ok.2
    change v.x=v.a+5000 ∧ v.b≤0 at h
    constructor <;> norm_num [coord]
    · linarith only [h,hv.lo]
    · nlinarith only [hv.circle,sq_nonneg v.y]
    · exact hv.ll
    · exact hv.lu

end
end ElevenPilot.EndpointDual
