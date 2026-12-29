module
public import SeamPlan
@[expose] public section

/-! # Points in a square from its center and rotation intervals

These points are in a common coordinate frame.  Membership is strict:
a single common point in two open squares gives a contradiction. -/
namespace ElevenPilot.Pressure.Seam
open Real Twelve Twelve.Three
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

structure Pin where
  x : ℤ
  y : ℤ

def hit (c : Cell) (p : Pin) (l r : ℤ) : Bool :=
  let m := (l/32).toNat
  let n := ((r+31)/32).toNat
  decide (0 ≤ l ∧ l ≤ r ∧ r ≤ 92160) &&
  bandForm (-p.x) (-p.y) (50000-c.c) m n &&
  bandForm p.x p.y (50000+c.a) m n &&
  bandForm (-p.y) p.x (50000-c.d) m n &&
  bandForm p.y (-p.x) (50000+c.b) m n

def guards (v : Region) (p : Pin) : Bool :=
  decide (v.hi < v.lo) || hit (reflect v.box) p v.lo v.hi

noncomputable section
def Pin.place (p : Pin) (z : ℝ) : Point :=
  Twelve.frame (-z) ((p.x:ℝ)/100000,(p.y:ℝ)/100000)

variable {p : Pin} {c : Cell} {q : Square} {z : ℝ} {l r : ℤ} {v : Region}

theorem Pin.project (p : Pin) (z a : ℝ) :
    Twelve.frame a (p.place z) = Twelve.frame (a-z) ((p.x:ℝ)/100000,(p.y:ℝ)/100000) := by
  simp only [Twelve.frame,place,cos_sub,sin_sub,cos_neg,sin_neg]
  congr 1 <;> ring

theorem bounds (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 92160)
    {a : ℝ} (ha : tick l ≤ a) (hb : a ≤ tick r) :
    ((r+31)/32).toNat ≤ 2880 ∧ (l/32).toNat ≤ 2880 ∧
    ((l/32).toNat:ℝ)*unit ≤ a ∧ a ≤ (((r+31)/32).toNat:ℝ)*unit := by
  have h₁ : 32*↑((l/32).toNat : ℕ) ≤ (l:ℝ) := by
    exact_mod_cast (show 32*↑((l/32).toNat : ℕ) ≤ l by omega)
  have h₂ : (r:ℝ) ≤ 32*↑(((r+31)/32).toNat : ℕ) := by
    exact_mod_cast (show r ≤ 32*↑(((r+31)/32).toNat : ℕ) by omega)
  refine ⟨by omega,by omega,?_⟩
  unfold tick turnUnit at ha hb
  unfold unit
  constructor
  · linarith only [ha,mul_le_mul_of_nonneg_right h₁ pi_pos.le]
  · linarith only [hb,mul_le_mul_of_nonneg_right h₂ pi_pos.le]

theorem hit_sound (h : hit c p l r = true) (hc : Fits c q)
    (hl : tick l ≤ q.θ-z) (hr : q.θ-z ≤ tick r) :
    q.inside (p.place z) := by
  simp only [hit,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨a,b,d⟩,h₁⟩,h₂⟩,h₃⟩,h₄⟩ := h
  obtain ⟨hu,hm,ha,hb⟩ := bounds a b d hl hr
  have l₁ := bandForm_lt hu hm ha hb h₁
  have l₂ := bandForm_lt hu hm ha hb h₂
  have l₃ := bandForm_lt hu hm ha hb h₃
  have l₄ := bandForm_lt hu hm ha hb h₄
  rw [Square.inside,Pin.project]
  simp only [Twelve.frame,abs_lt]
  push_cast at l₁ l₂ l₃ l₄
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · linarith only [l₁,hc.2.2.1]
  · linarith only [l₂,hc.1]
  · linarith only [l₃,hc.2.2.2]
  · linarith only [l₄,hc.2.1]

def actual (q : Square) : Square := ⟨q.a,-q.b,q.θ⟩

theorem physical (q : Square) (x : Point) :
    (actual (face q)).inside x ↔ q.inside x := by
  unfold face
  split
  · simp only [actual,neg_neg]
  · simp only [Square.inside,Twelve.frame,actual,cos_add_pi_div_two,sin_add_pi_div_two]
    have hx : x.2*cos q.θ - x.1*sin q.θ-q.b =
        x.1* -sin q.θ+x.2*cos q.θ-q.b := by ring
    have hy : x.2* -sin q.θ-x.1*cos q.θ- -q.a =
        -(x.1*cos q.θ+x.2*sin q.θ-q.a) := by ring
    rw [←hx,hy,abs_neg,and_comm]

theorem guarded (hr : Located v (face q) z) (hh : guards v p = true) :
    q.inside (p.place z) := by
  rw [guards,Bool.or_eq_true,decide_eq_true_eq] at hh
  rcases hh with he|he
  · have h₁ := mul_lt_mul_of_pos_right (Int.cast_lt (R:=ℝ) |>.mpr he) turnUnit_pos
    exact False.elim (not_lt_of_ge (hr.lower.trans hr.upper) h₁)
  apply (physical q _).mp
  have hc : Fits (reflect v.box) (actual (face q)) := by
    simp only [Fits,reflect,actual,Int.cast_neg,mul_neg,neg_le_neg_iff]
    exact ⟨hr.fits.1,hr.fits.2.2.2,hr.fits.2.2.1,hr.fits.2.1⟩
  exact hit_sound he hc hr.lower hr.upper

end
end ElevenPilot.Pressure.Seam
