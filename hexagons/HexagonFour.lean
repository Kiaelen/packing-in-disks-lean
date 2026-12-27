module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic

@[expose] public section

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

-- HexConst.lean
section
/-! Constants for four regular hexagons of side one. -/
namespace Hex4
noncomputable section
open Real

def h : ℝ := Real.sqrt 3 / 2
def R : ℝ := (21 - Real.sqrt 145) / 4
def D : ℝ := 2*h*(3-R)
def q : ℝ := h - D/2
def K : ℝ := 12*q/π
def shift (X Y : ℝ) : ℝ := (X/2 + h*Y - D/2)/K

lemma h_sq : h^2 = 3/4 := by
  rw [h, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma h_bounds : 866/1000 < h ∧ h < 867/1000 := by
  have hp : 0 < h := by unfold h; positivity
  constructor <;> nlinarith [h_sq]

lemma h_pos : 0 < h := by linarith [h_bounds.1]

lemma R_bounds : 2239/1000 < R ∧ R < 224/100 := by
  have e := Real.sq_sqrt (show (0:ℝ) ≤ 145 by norm_num)
  unfold R
  constructor <;> nlinarith [Real.sqrt_nonneg 145]

lemma R_pos : 0 < R := by linarith [R_bounds.1]

lemma R_poly : 2*R^2 - 21*R + 37 = 0 := by
  unfold R
  linear_combination Real.sq_sqrt (show (0:ℝ) ≤ 145 by norm_num) / 8

lemma D_bounds : 1316/1000 < D ∧ D < 132/100 := by
  unfold D
  obtain ⟨h₁,h₂⟩ := h_bounds
  obtain ⟨r₁,r₂⟩ := R_bounds
  constructor <;> nlinarith

lemma D_pos : 0 < D := by linarith [D_bounds.1]

lemma D_sq : (D+h)^2 + (1/2:ℝ)^2 = R^2 := by
  unfold D
  linear_combination (7-2*R)^2 * h_sq + R_poly

lemma contact : D/2 + h*(R-1) = 2*h := by unfold D; ring

lemma q_eq : q = h*(R-2) := by unfold q D; ring

lemma q_bounds : 206/1000 < q ∧ q < 2081/10000 := by
  rw [q_eq]
  obtain ⟨h₁,h₂⟩ := h_bounds
  obtain ⟨r₁,r₂⟩ := R_bounds
  constructor <;> nlinarith

lemma K_pi : K * π = 12*q := by rw [K, div_mul_cancel₀ _ Real.pi_pos.ne']

lemma K_bounds : 78/100 < K ∧ K < 81/100 := by
  rw [K, lt_div_iff₀ Real.pi_pos, div_lt_iff₀ Real.pi_pos]
  constructor <;> linarith [Real.pi_gt_d2, Real.pi_lt_d2, q_bounds.1, q_bounds.2]

lemma K_pos : 0 < K := by linarith [K_bounds.1]

lemma shift_mul (X Y : ℝ) : K * shift X Y = X/2 + h*Y - D/2 := by
  rw [shift, mul_div_cancel₀ _ K_pos.ne']

end
end Hex4
end

-- HWorld.lean
section
/-! A regular hexagon given by the three pairs of parallel supporting
lines. Its vertices in body coordinates are (0, ±1) and (±h, ±1/2). -/

namespace Hex4
open Real Set
noncomputable section

structure Tile where
  c : ℝ × ℝ
  θ : ℝ

def X (a : ℝ) (p : ℝ × ℝ) : ℝ := p.1*cos a + p.2*sin a

def Y (a : ℝ) (p : ℝ × ℝ) : ℝ := -p.1*sin a + p.2*cos a

def world (a x y : ℝ) : ℝ × ℝ :=
  (x*cos a-y*sin a, x*sin a+y*cos a)

def shell (x y : ℝ) : Prop :=
  |x| ≤ h ∧ |x/2 + h*y| ≤ h ∧ |x/2 - h*y| ≤ h

def Tile.body (w : Tile) : Set (ℝ × ℝ) :=
  {p | shell (X w.θ (p - w.c)) (Y w.θ (p - w.c))}

def Fits (w : Tile) (r : ℝ) : Prop :=
  ∀ p ∈ w.body, p.1^2 + p.2^2 ≤ r^2

def low (w : Tile) (a : ℝ) : ℝ := sInf (X a '' w.body)

lemma X_add (a : ℝ) (p q : ℝ × ℝ) : X a (p+q) = X a p + X a q := by
  simp only [X,Prod.fst_add,Prod.snd_add]
  ring

lemma Y_add (a : ℝ) (p q : ℝ × ℝ) : Y a (p+q) = Y a p + Y a q := by
  simp only [Y,Prod.fst_add,Prod.snd_add]
  ring

lemma X_sub (a : ℝ) (p q : ℝ × ℝ) : X a (p-q) = X a p - X a q := by
  simp only [X,Prod.fst_sub,Prod.snd_sub]
  ring

lemma Y_sub (a : ℝ) (p q : ℝ × ℝ) : Y a (p-q) = Y a p - Y a q := by
  simp only [Y,Prod.fst_sub,Prod.snd_sub]
  ring

lemma X_world (a x y : ℝ) : X a (world a x y) = x := by
  unfold X world
  dsimp only
  linear_combination x * Real.sin_sq_add_cos_sq a

lemma Y_world (a x y : ℝ) : Y a (world a x y) = y := by
  unfold Y world
  dsimp only
  linear_combination y * Real.sin_sq_add_cos_sq a

lemma XY_sq (a : ℝ) (p : ℝ × ℝ) : X a p ^ 2 + Y a p ^ 2 = p.1^2 + p.2^2 := by
  unfold X Y
  linear_combination (p.1^2+p.2^2)*Real.sin_sq_add_cos_sq a

lemma X_turn (a b : ℝ) (p : ℝ × ℝ) :
    X b p = X a p*cos (b-a) + Y a p*sin (b-a) := by
  unfold X Y
  rw [cos_sub, sin_sub]
  linear_combination -(p.1*cos b + p.2*sin b)*Real.sin_sq_add_cos_sq a

lemma mem_world (w : Tile) {x y : ℝ} (hs : shell x y) :
    w.c + world w.θ x y ∈ w.body := by
  change shell (X w.θ _) (Y w.θ _)
  rw [add_sub_cancel_left, X_world, Y_world]
  exact hs

lemma shell_bounds {x y : ℝ} (hv : shell x y) :
    |x| ≤ h ∧ |y| ≤ 1 ∧ x^2 + y^2 ≤ 1 := by
  obtain ⟨hx, hp, hm⟩ := hv
  obtain ⟨hp₁,hp₂⟩ := abs_le.mp hp
  obtain ⟨hm₁,hm₂⟩ := abs_le.mp hm
  have hs : h*|y| ≤ h - |x|/2 := by
    rcases le_total 0 x with h₁|h₁ <;> rcases le_total 0 y with h₂|h₂ <;>
      simp only [abs_of_nonneg,abs_of_nonpos,h₁,h₂] <;> linarith
  have hy : |y| ≤ 1 := by
    apply (mul_le_mul_iff_right₀ h_pos).mp
    linarith [abs_nonneg x]
  refine ⟨hx,hy,?_⟩
  have hh := pow_le_pow_left₀ (mul_nonneg h_pos.le (abs_nonneg y)) hs 2
  rw [mul_pow, sq_abs, h_sq, sub_sq, div_pow, sq_abs, h_sq] at hh
  have hh' := mul_le_mul_of_nonneg_left hx (abs_nonneg x)
  rw [← pow_two, sq_abs] at hh'
  linarith

lemma low_le (w : Tile) (a : ℝ) {p : ℝ × ℝ} (hp : p ∈ w.body) :
    low w a ≤ X a p := by
  apply csInf_le _ (show X a p ∈ X a '' w.body from ⟨p,hp,rfl⟩)
  refine ⟨X a w.c - 1,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  have hs := (shell_bounds hz).2.2
  rw [XY_sq, ← XY_sq a, X_sub] at hs
  nlinarith [sq_nonneg (Y a (z-w.c))]

end
end Hex4
end

-- HexUpper.lean
section
/-! The construction credited to Maurizio Morandi. All four tiles are parallel.
The four diagonal contacts occur on the common supporting lines. -/
namespace Hex4
open Real Set
noncomputable section

def upright (x y : ℝ) : Tile := ⟨(x,y),0⟩

lemma at_upright (x y : ℝ) (z : ℝ × ℝ) :
    z ∈ (upright x y).body ↔ shell (z.1-x) (z.2-y) := by
  change shell (X 0 (z-(x,y))) (Y 0 (z-(x,y))) ↔ _
  simp [X,Y]

lemma interior_upright {x y : ℝ} {z : ℝ × ℝ} (hz : z ∈ interior (upright x y).body) :
    |z.1-x| < h ∧ |z.2-y| ≤ 1 ∧
    |(z.1-x)/2 + h*(z.2-y)| < h ∧ |(z.1-x)/2 - h*(z.2-y)| < h := by
  have hy := (shell_bounds ((at_upright _ _ _).mp (interior_subset hz))).2.1
  obtain ⟨r,hr,inc⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  have perturb (b : ℝ) (hb : |b| < r) : shell (z.1+b-x) (z.2-y) := by
    have e : (z.1+b,z.2) ∈ Metric.ball z r := by
      rw [Metric.mem_ball,Prod.dist_eq]
      simp only [Real.dist_eq,add_sub_cancel_left,sub_self,abs_zero]
      exact max_lt hb hr
    exact (at_upright x y (z.1+b,z.2)).mp (inc e)
  obtain ⟨a₁,a₂,a₃⟩ := perturb (r/2) (abs_lt.mpr ⟨by linarith,by linarith⟩)
  obtain ⟨b₁,b₂,b₃⟩ := perturb (-r/2) (abs_lt.mpr ⟨by linarith,by linarith⟩)
  refine ⟨?_,hy,?_,?_⟩ <;> rw [abs_lt] <;> constructor <;>
    linarith only [hr,(abs_le.mp a₁).2,(abs_le.mp a₂).2,(abs_le.mp a₃).2,
      (abs_le.mp b₁).1,(abs_le.mp b₂).1,(abs_le.mp b₃).1]

def construction : Fin 4 → Tile :=
  ![upright D 0,upright 0 (1-R),upright (-D) 0,upright 0 (R-1)]

lemma construction_fits (i : Fin 4) : Fits (construction i) R := by
  intro p hp
  have r : 0 ≤ R-1 := by linarith [R_bounds.1]
  fin_cases i
  · have e := shell_bounds ((at_upright D 0 p).mp hp)
    nlinarith only [e.2.2,mul_le_mul_of_nonneg_left (abs_le.mp e.1).2 D_pos.le,D_sq,h_sq]
  · have e := shell_bounds ((at_upright 0 (1-R) p).mp hp)
    nlinarith only [e.2.2,mul_le_mul_of_nonneg_left (abs_le.mp e.2.1).1 r]
  · have e := shell_bounds ((at_upright (-D) 0 p).mp hp)
    nlinarith only [e.2.2,mul_le_mul_of_nonneg_left (abs_le.mp e.1).1 D_pos.le,D_sq,h_sq]
  · have e := shell_bounds ((at_upright 0 (R-1) p).mp hp)
    nlinarith only [e.2.2,mul_le_mul_of_nonneg_left (abs_le.mp e.2.1).2 r]

def ux : Fin 4 → ℝ := ![D,0,-D,0]
def uy : Fin 4 → ℝ := ![0,1-R,0,R-1]

lemma construction_at (i : Fin 4) : construction i = upright (ux i) (uy i) := by
  fin_cases i <;> rfl

lemma distances (i j : Fin 4) (hne : i ≠ j) :
    2*h ≤ |ux i - ux j| ∨ 2 < |uy i - uy j| ∨
    2*h ≤ |(ux i - ux j)/2 + h*(uy i - uy j)| ∨
    2*h ≤ |(ux i - ux j)/2 - h*(uy i - uy j)| := by
  have g : h ≤ D := by linarith [h_bounds.2,D_bounds.1]
  have r : 2 < R := by linarith [R_bounds.1]
  by_contra! hbad
  obtain ⟨hx,hy,ha,hb⟩ := hbad
  rw [abs_lt] at hx ha hb
  rw [abs_le] at hy
  fin_cases i <;> fin_cases j <;> try exact (hne rfl).elim
  all_goals
    simp [ux,uy] at hx hy ha hb
    linarith only [g,r,contact,hx,hy,ha,hb]

lemma construction_disjoint (i j : Fin 4) (hne : i ≠ j) :
    Disjoint (interior (construction i).body) (interior (construction j).body) := by
  rw [construction_at i,construction_at j,Set.disjoint_left]
  intro z ei ej
  obtain ⟨h₁,h₂,h₃,h₄⟩ := interior_upright ei
  obtain ⟨g₁,g₂,g₃,g₄⟩ := interior_upright ej
  rw [abs_lt] at h₁ h₃ h₄ g₁ g₃ g₄
  rw [abs_le] at h₂ g₂
  rcases distances i j hne with e|e|e|e
  · exact (not_lt.mpr e) (abs_lt.mpr ⟨by linarith,by linarith⟩)
  · exact (not_le.mpr e) (abs_le.mpr ⟨by linarith,by linarith⟩)
  · exact (not_lt.mpr e) (abs_lt.mpr ⟨by linarith,by linarith⟩)
  · exact (not_lt.mpr e) (abs_lt.mpr ⟨by linarith,by linarith⟩)

theorem four_upper :
    ∃ W : Fin 4 → Tile, (∀ i, Fits (W i) R) ∧
      ∀ i j, i ≠ j → Disjoint (interior (W i).body) (interior (W j).body) :=
  ⟨construction,construction_fits,construction_disjoint⟩

end
end Hex4
end

-- HexBounds.lean
section
/-! Bounds on the center of a tile in a canonical sector. -/
namespace Hex4
noncomputable section
open Real

structure Arc (A y : ℝ) : Prop where
  hy : 0 ≤ y
  cone : 2*h*y ≤ A
  eq : (A+h)^2 + (y+1/2)^2 = R^2

lemma reach_arc {x y : ℝ} (hy : 0 ≤ y) (hc : 2*h*y ≤ x)
    (hr : (x+h)^2+(y+1/2)^2 ≤ R^2) :
    ∃ A : ℝ, x ≤ A ∧ Arc A y := by
  let d := R^2 - (y+1/2)^2
  have hs : (x+h)^2 ≤ d := by dsimp [d]; linarith
  have hd := (sq_nonneg _).trans hs
  have hx : x+h ≤ √d := by
    nlinarith [Real.sq_sqrt hd, Real.sqrt_nonneg d]
  have hxa : x ≤ √d - h := by linarith
  refine ⟨_, hxa, hy, hc.trans hxa, ?_⟩
  rw [sub_add_cancel, Real.sq_sqrt hd]
  unfold d
  ring

lemma center_dot_le {x y : ℝ} (hy : 0 ≤ y) (hc : 2*h*y ≤ x)
    (hr : (x+h)^2+(y+1/2)^2 ≤ R^2) (t : ℝ) :
    x*cos t+y*sin t ≤ D := by
  have hx : 0 ≤ x := (by have := h_pos; positivity : 0 ≤ 2*h*y).trans hc
  have hm := mul_le_mul_of_nonneg_left hc (mul_nonneg h_pos.le hy)
  have hz : 3*(x^2+y^2) ≤ (2*h*x+y)^2 := by
    have e : 4*h^2*x^2 = 3*x^2 := by rw [h_sq]; ring
    have e' : h*y*(2*h*y) = 3*y^2/2 := by linear_combination 2*y^2 * h_sq
    linarith [sq_nonneg y]
  have hd : x^2+y^2 ≤ D^2 := by
    by_contra! h'
    have hs : (2*h*D)^2 < (2*h*x+y)^2 := by
      rw [mul_pow, mul_pow, h_sq]
      linarith
    have hm' : 2*h*D < 2*h*x+y := by
      have : 0 ≤ 2*h*x+y := by have := h_pos; positivity
      nlinarith
    linarith [D_sq]
  have e : (x*cos t+y*sin t)^2 + (x*sin t-y*cos t)^2 = x^2 + y^2 := by
    linear_combination (x^2+y^2) * Real.sin_sq_add_cos_sq t
  nlinarith only [e, hd, D_pos, sq_nonneg (x*sin t-y*cos t)]

namespace Arc
variable {A y : ℝ} (a : Arc A y)
include a

lemma nonneg : 0 ≤ A :=
  (mul_nonneg (by linarith [h_pos] : 0 ≤ 2*h) a.hy).trans a.cone

lemma y_max : y ≤ (R-1)/2 := by
  have hf : 2*h*(y+1/2) ≤ A+h := by linarith [a.cone]
  have hs := pow_le_pow_left₀ (by have := h_pos; have := a.hy; positivity) hf 2
  rw [mul_pow, mul_pow, h_sq] at hs
  nlinarith [a.eq, R_pos]

lemma lower : h*(R-1) ≤ A := by
  have hf : (y+1/2)^2 ≤ (R/2)^2 := by
    exact pow_le_pow_left₀ (by linarith [a.hy]) (by linarith [a.y_max]) _
  have hs : (h*R)^2 ≤ (A+h)^2 := by
    rw [mul_pow, h_sq]
    linarith [a.eq]
  have hh : h*R ≤ A+h := by nlinarith [a.nonneg,h_pos]
  linarith

lemma upper : A ≤ D := by
  nlinarith only [D_sq, a.eq, a.hy, D_pos, h_pos, sq_nonneg y]

lemma num_lower : 107/100 < A := by
  nlinarith [a.lower, h_bounds.1, R_bounds.1]

lemma num_y : y < 62/100 := by linarith [a.y_max, R_bounds.2]

lemma gap : (D-A)*(D+A+2*h) = y+y^2 := by linarith [a.eq, D_sq]

lemma gap_lo : y/5 ≤ D-A := by
  have hd : D+A+2*h ≤ 5 := by linarith [a.upper, D_bounds.2, h_bounds.2]
  linarith [a.gap, mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr a.upper), sq_nonneg y]

lemma gap_hi : D-A ≤ y := by
  have hd : 1+y ≤ D+A+2*h := by
    linarith [a.num_lower, D_bounds.1, h_bounds.1, a.num_y]
  have hc : (D-A)*(1+y) ≤ y*(1+y) := by
    linarith [a.gap, mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr a.upper)]
  exact (mul_le_mul_iff_left₀ (by linarith [a.hy] : 0 < 1+y)).mp hc

lemma tangent_eq :
    (h*(A+h)+(y+1/2)/2)^2 + ((A+h)/2-h*(y+1/2))^2 = R^2 := by
  linear_combination a.eq + ((A+h)^2+(y+1/2)^2)*h_sq

lemma tangent : 3*A/2+h*y ≤ 2*h*(R-1) := by
  have hp : h*(A+h)+(y+1/2)/2 ≤ R := by
    nlinarith only [a.tangent_eq,R_pos,sq_nonneg ((A+h)/2-h*(y+1/2))]
  have hu : h*A+y/2 ≤ R-1 := by linarith [h_sq]
  have hm := mul_le_mul_of_nonneg_left hu h_pos.le
  have e : h*(h*A) = 3*A/4 := by linear_combination A*h_sq
  linarith

lemma tangent_sharp (he : 3*A/2+h*y = 2*h*(R-1)) :
    A = h*(R-1) ∧ y = (R-1)/2 := by
  have e : h*(h*A) = 3*A/4 := by linear_combination A*h_sq
  have hu : h*A+y/2 = R-1 := by
    apply mul_left_cancel₀ h_pos.ne' (a := h)
    linarith
  have hp : h*(A+h)+(y+1/2)/2 = R := by linarith [h_sq]
  have ht := a.tangent_eq
  rw [hp] at ht
  have hl : (A+h)/2-h*(y+1/2) = 0 := by nlinarith
  have hl' := congrArg (fun z => h*z) hl
  have e' : h*(h*y) = 3*y/4 := by linear_combination y*h_sq
  have ey : y = (R-1)/2 := by linarith [h_sq]
  rw [ey] at hl
  exact ⟨by linarith,ey⟩

lemma shift_range : 0 ≤ shift A y ∧ shift A y ≤ π/6 := by
  constructor
  · apply (mul_le_mul_iff_right₀ K_pos).mp
    nlinarith only [a.gap_hi, shift_mul A y, h_bounds.1, a.hy]
  · apply (mul_le_mul_iff_right₀ K_pos).mp
    linarith [a.tangent, a.lower, shift_mul A y, contact,
      show K * π = 12 * (h-D/2) from K_pi]

end Arc
end
end Hex4
end

-- HexCalculus.lean
section
/-! One-variable estimates for the separating projections. -/
namespace Hex4
noncomputable section
open Real

lemma slope_point {F G : ℝ → ℝ} (df : ∀ t, HasDerivAt F (G t) t)
    {u v : ℝ} (hu : u < v) : ∃ z : ℝ, u < z ∧ z < v ∧
      F v - F u = G z * (v-u) := by
  obtain ⟨z, hz, e⟩ := exists_hasDerivAt_eq_slope F G hu
    (fun t _ => (df t).continuousAt.continuousWithinAt) (fun t _ => df t)
  exact ⟨z,hz.1,hz.2,((eq_div_iff (sub_pos.mpr hu).ne').mp e).symm⟩

lemma strict_chord {F G H : ℝ → ℝ} (df : ∀ t, HasDerivAt F (G t) t)
    (dg : ∀ t, HasDerivAt G (H t) t) {u t v : ℝ} (hu : u < t) (hv : t < v)
    (hf : F v < F u) (hc : ∀ z, u ≤ z → z ≤ v → 0 ≤ H z) :
    F t < F u := by
  obtain ⟨x,hx,hx',ex⟩ := slope_point df hu
  obtain ⟨y,hy,hy',ey⟩ := slope_point df hv
  obtain ⟨z,hz,hz',ez⟩ := slope_point dg (hx'.trans hy)
  have hxy : G x ≤ G y := by
    linarith [mul_nonneg (hc z (hx.trans hz).le (hz'.trans hy').le)
      (sub_nonneg.mpr (hx'.trans hy).le)]
  by_contra! hh
  have hG : 0 ≤ G x := by
    by_contra! hn
    linarith [mul_neg_of_neg_of_pos hn (sub_pos.mpr hu)]
  linarith [mul_nonneg (hG.trans hxy) (sub_nonneg.mpr hv.le)]

lemma dot_mean (a b : ℝ) {u v : ℝ} (hu : u < v) :
    ∃ z : ℝ, u < z ∧ z < v ∧ a*cos v+b*sin v-(a*cos u+b*sin u) =
      (a*(-sin z)+b*cos z)*(v-u) :=
  slope_point (F := fun t => a*cos t+b*sin t)
    (G := fun t => a*(-sin t)+b*cos t)
    (fun t => ((Real.hasDerivAt_cos t).const_mul a).add
      ((Real.hasDerivAt_sin t).const_mul b)) hu

lemma short_dot {a b u v : ℝ} (ha : a^2 ≤ 1/4) (hb : b^2 ≤ 1/4)
    (hu : u < v) :
    -(K*(v-u)) < a*cos v+b*sin v-(a*cos u+b*sin u) ∧
      a*cos v+b*sin v-(a*cos u+b*sin u) < K*(v-u) := by
  obtain ⟨z,_,_,e⟩ := dot_mean a b hu
  rw [e]
  have he : (a*(-sin z)+b*cos z)^2+(a*cos z+b*sin z)^2 = a^2+b^2 := by
    linear_combination (a^2+b^2)*Real.sin_sq_add_cos_sq z
  have hs : (a*(-sin z)+b*cos z)^2 ≤ 1/2 := by
    linarith [sq_nonneg (a*cos z+b*sin z)]
  have h₁ : -K < a*(-sin z)+b*cos z := by nlinarith only [hs,K_bounds.1]
  have h₂ : a*(-sin z)+b*cos z < K := by nlinarith only [hs,K_bounds.1]
  rw [← neg_mul]
  exact ⟨mul_lt_mul_of_pos_right h₁ (sub_pos.mpr hu),
         mul_lt_mul_of_pos_right h₂ (sub_pos.mpr hu)⟩

lemma steeper {a b v : ℝ} (ha : 107/100 < a) (hb : b ≤ 0)
    (hu : π/3 < v) (hv : v ≤ π/2) :
    a*cos v+b*sin v+K*v < a/2+b*h+K*(π/3) := by
  obtain ⟨z,hz,hz',e⟩ := dot_mean a b hu
  have hs : h ≤ sin z := by
    rw [show h = sin (π/3) from Real.sin_pi_div_three.symm]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (hz'.le.trans hv) hz.le
  have hc : 0 ≤ cos z := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [Real.pi_pos]) (hz'.le.trans hv)
  have hh : a*(-sin z)+b*cos z < -K := by
    nlinarith only [ha,hs,K_bounds.2,h_bounds.1,mul_nonpos_of_nonpos_of_nonneg hb hc]
  rw [Real.cos_pi_div_three,show sin (π/3) = h from Real.sin_pi_div_three] at e
  linarith [mul_lt_mul_of_pos_right hh (sub_pos.mpr hu)]

lemma cos_floor {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ π/3) : 1/2 ≤ cos u := by
  rw [← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi hu (by linarith [Real.pi_pos]) hv

lemma small_cos_floor {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ π/6) : h ≤ cos u := by
  rw [show h = cos (π/6) from Real.cos_pi_div_six.symm]
  exact Real.cos_le_cos_of_nonneg_of_le_pi hu (by linarith [Real.pi_pos]) hv

lemma small_sin_floor {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ π/6) : h*u ≤ sin u := by
  rcases hu.eq_or_lt with he|hh
  · rw [← he, Real.sin_zero, mul_zero]
  obtain ⟨z,hz,hz',e⟩ := slope_point (F := sin) (G := cos) Real.hasDerivAt_sin hh
  rw [Real.sin_zero, sub_zero, sub_zero] at e
  exact e.symm ▸ mul_le_mul_of_nonneg_right (small_cos_floor hz.le (hz'.le.trans hv)) hu

end
end Hex4
end

-- HexEnvelope.lean
section
/-! An upper envelope for negative angles between zero and π/4.
    It comes from Cauchy–Schwarz on the outermost vertex. -/
namespace Hex4
noncomputable section
open Real

def envelope (u : ℝ) : ℝ := 2*R*cos (π/6+u/2) - 2*h*cos u + K*u
def envelope' (u : ℝ) : ℝ := -(R*sin (π/6+u/2)) + 2*h*sin u + K
def envelope'' (u : ℝ) : ℝ := -(R/2*cos (π/6+u/2)) + 2*h*cos u

lemma envelope_deriv (t : ℝ) : HasDerivAt envelope (envelope' t) t := by
  have a := (((hasDerivAt_id' t).div_const 2).const_add (π/6)).cos.const_mul (2*R)
  have b := (Real.hasDerivAt_cos t).const_mul (2*h)
  have c := (hasDerivAt_id' t).const_mul K
  unfold envelope envelope'
  convert (a.sub b).add c using 1
  ring

lemma envelope_deriv' (t : ℝ) : HasDerivAt envelope' (envelope'' t) t := by
  have a := ((((hasDerivAt_id' t).div_const 2).const_add (π/6)).sin.const_mul R).neg
  have b := (Real.hasDerivAt_sin t).const_mul (2*h)
  unfold envelope' envelope''
  convert (a.add b).add_const K using 1
  ring

lemma envelope_convex (u : ℝ) (hu : 0 ≤ u) (hv : u ≤ π/4) : 0 ≤ envelope'' u := by
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (y := π/6+u/2) hu
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have h₀ : 0 ≤ cos u := by linarith [cos_floor hu (by linarith [Real.pi_pos])]
  have hi : R/2 ≤ 2*h := by linarith [R_bounds.2,h_bounds.1]
  unfold envelope''
  linarith [mul_le_mul_of_nonneg_left hc R_pos.le, mul_le_mul_of_nonneg_right hi h₀]

lemma root_two_low : (1414:ℝ)/1000 < √2 := by
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg 2]

lemma half_cos_bound : cos (π/6 + π/4/2) < 61/100 := by
  have hc := Real.cos_two_mul (π/6+π/4/2)
  rw [show 2*(π/6+π/4/2) = π/3 + π/4 by ring, Real.cos_add,
      Real.cos_pi_div_three, Real.cos_pi_div_four, Real.sin_pi_div_four,
      show sin (π/3) = h from Real.sin_pi_div_three] at hc
  have hl : (h-1/2)*√2 > 516/1000 := by
    nlinarith only [h_bounds.1, root_two_low]
  nlinarith only [hc,hl]

lemma envelope_zero : envelope 0 = h + D/2 + 3*q := by
  unfold envelope q
  rw [Real.cos_zero, zero_div, add_zero, show cos (π/6) = h from Real.cos_pi_div_six]
  linarith [contact]

lemma envelope_drop : envelope (π/4) < envelope 0 := by
  rw [envelope_zero]
  unfold envelope
  rw [Real.cos_pi_div_four]
  have hs : R*cos (π/6+π/4/2) < (224/100)*(61/100) := by
    exact lt_trans (mul_lt_mul_of_pos_left half_cos_bound R_pos)
      (mul_lt_mul_of_pos_right R_bounds.2 (by norm_num))
  have he : 1224/1000 < h*√2 := by nlinarith only [h_bounds.1,root_two_low]
  linarith only [hs,he,h_bounds.1,D_bounds.1,K_pi]

lemma envelope_lt {u : ℝ} (hu : 0 < u) (hv : u ≤ π/4) :
    envelope u < h+D/2+3*q := by
  rw [← envelope_zero]
  rcases hv.eq_or_lt with he|ht
  · exact he.symm ▸ envelope_drop
  exact strict_chord envelope_deriv envelope_deriv' hu ht envelope_drop envelope_convex

lemma envelope_circle (u : ℝ) :
    (cos u+1/2)^2 + (h-sin u)^2 = (2*cos (π/6+u/2))^2 := by
  have hc := Real.cos_two_mul (π/6+u/2)
  rw [show 2*(π/6+u/2) = π/3 + u by ring, Real.cos_add,
      Real.cos_pi_div_three, show sin (π/3) = h from Real.sin_pi_div_three] at hc
  linarith only [hc,Real.sin_sq_add_cos_sq u,h_sq]

lemma Arc.envelope_dot {A y : ℝ} (a : Arc A y) {u : ℝ}
    (hu : 0 ≤ u) (hv : u ≤ π/4) :
    (A+h)*(cos u+1/2)+(y+1/2)*(h-sin u) ≤ 2*R*cos (π/6+u/2) := by
  have hp : 0 ≤ 2*R*cos (π/6+u/2) := by
    have hc := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (x := π/6+u/2)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have := R_pos
    positivity
  have hs : ((A+h)*(cos u+1/2)+(y+1/2)*(h-sin u))^2 +
      ((A+h)*(h-sin u)-(y+1/2)*(cos u+1/2))^2 = (2*R*cos (π/6+u/2))^2 := by
    linear_combination ((cos u+1/2)^2+(h-sin u)^2)*a.eq + R^2*envelope_circle u
  nlinarith only [hs,hp,sq_nonneg ((A+h)*(h-sin u)-(y+1/2)*(cos u+1/2))]

lemma Arc.negative_short {A y : ℝ} (a : Arc A y) {u : ℝ}
    (hu : 0 < u) (hv : u ≤ π/4) :
    (A-h)*cos u-(y+1/2)*sin u + K*(u+shift A y) < 3*q := by
  have he := envelope_lt hu hv
  unfold envelope at he
  linarith only [he, a.envelope_dot hu.le hv, shift_mul A y]

end
end Hex4
end

-- HexAcute.lean
section
/-! The projection bound for angles between -π/2 and π/2. -/
namespace Hex4
noncomputable section
open Real

def Special (A y t : ℝ) : Prop :=
  t = π/3 ∨ (t = 0 ∧ A = h*(R-1) ∧ y = (R-1)/2) ∨
    (t = -(π/3) ∧ A = D ∧ y = 0)

lemma q_identity : h-D/2 = q := rfl

namespace Arc
variable {A y : ℝ} (a : Arc A y)
include a

lemma lipschitz_left {u v : ℝ} (hu : u < v) :
    (A-h)*cos v+(y-1/2)*sin v-((A-h)*cos u+(y-1/2)*sin u) < K*(v-u) ∧
    -(K*(v-u)) < (A-h)*cos v+(y-1/2)*sin v-((A-h)*cos u+(y-1/2)*sin u) := by
  have ha : (A-h)^2 ≤ 1/4 := by
    nlinarith only [a.num_lower, a.upper, D_bounds.2, h_bounds.1, h_bounds.2]
  have hb : (y-1/2)^2 ≤ 1/4 := by nlinarith only [a.num_y,a.hy]
  exact (short_dot ha hb hu).symm

omit a in
lemma pos_endpoint (A y : ℝ) :
    (A-h)*cos (π/3)+(y-1/2)*sin (π/3)+K*(π/3-shift A y) = 3*q := by
  rw [Real.cos_pi_div_three, show sin (π/3) = h from Real.sin_pi_div_three]
  linarith only [shift_mul A y,K_pi,q_identity]

lemma pos_inner {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ π/3) :
    (A-h)*cos u+(y-1/2)*sin u+K*|u-shift A y| ≤ 3*q ∧
      ((A-h)*cos u+(y-1/2)*sin u+K*|u-shift A y| = 3*q → Special A y u) := by
  rcases le_total u (shift A y) with hs|hs
  · rw [abs_of_nonpos (sub_nonpos.mpr hs)]
    rcases hu.eq_or_lt with he|ht
    · subst u
      rw [Real.cos_zero, Real.sin_zero]
      constructor
      · linarith only [a.tangent, contact, shift_mul A y,q_identity]
      intro hh
      exact Or.inr (Or.inl ⟨rfl,a.tangent_sharp
        (by linarith only [hh,shift_mul A y,q_identity,contact])⟩)
    have hb := (a.lipschitz_left ht).1
    rw [Real.cos_zero,Real.sin_zero] at hb
    constructor
    · linarith only [hb,a.tangent,contact,shift_mul A y,q_identity]
    intro hh
    exfalso
    linarith only [hb,hh,a.tangent,contact,shift_mul A y,q_identity]
  rw [abs_of_nonneg (sub_nonneg.mpr hs)]
  rcases hv.eq_or_lt with he|ht
  · subst u
    exact ⟨(pos_endpoint A y).le,fun _ => Or.inl rfl⟩
  have hb := (a.lipschitz_left ht).2
  constructor
  · linarith only [hb,(pos_endpoint A y)]
  intro hh
  exfalso
  linarith only [hb,hh,(pos_endpoint A y)]

lemma neg_reduction {u : ℝ} (hu : π/4 ≤ u) (hv : u ≤ π/3) :
    (A-h)*cos u-(y+1/2)*sin u+K*(u+shift A y) ≤
      (D-h)*cos u-1/2*sin u+K*u - y/100 := by
  have hp : 0 ≤ u := by linarith [Real.pi_pos]
  have hq := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) hu
  rw [Real.sin_pi_div_four] at hq
  have hm : h-sin u ≤ 19/100 := by linarith [root_two_low,h_bounds.2]
  have e₁ := mul_le_mul_of_nonneg_left hm a.hy
  have e₂ := mul_le_mul_of_nonneg_left (cos_floor hp hv) (sub_nonneg.mpr a.upper)
  linarith only [a.gap_lo,e₁,e₂,shift_mul A y]

lemma neg_inner {u : ℝ} (hu : 0 < u) (hv : u ≤ π/3) :
    (A-h)*cos u-(y+1/2)*sin u+K*(u+shift A y) ≤ 3*q ∧
      ((A-h)*cos u-(y+1/2)*sin u+K*(u+shift A y) = 3*q → Special A y (-u)) := by
  rcases le_total u (π/4) with he|ht
  · have hs := a.negative_short hu he
    exact ⟨hs.le,fun hh => (hs.ne hh).elim⟩
  have hr := a.neg_reduction ht hv
  have he : (D-h)*cos (π/3)-1/2*sin (π/3)+K*(π/3) = 3*q := by
    rw [Real.cos_pi_div_three,show sin (π/3) = h from Real.sin_pi_div_three]
    linarith only [K_pi,q_identity]
  rcases hv.eq_or_lt with hh|hl
  · subst u
    constructor
    · linarith only [hr,he,a.hy]
    intro hh
    have hy : y = 0 := by linarith only [hr,he,a.hy,hh]
    exact Or.inr (Or.inr ⟨rfl,by linarith [a.gap_hi,a.upper],hy⟩)
  have ha : (D-h)^2 ≤ 1/4 := by nlinarith [D_bounds.1, D_bounds.2,h_bounds.1,h_bounds.2]
  have hb := (short_dot ha (show (-(1/2:ℝ))^2 ≤ 1/4 by norm_num) hl).1
  constructor
  · linarith only [hr,he,hb,a.hy]
  intro hh
  exfalso
  linarith only [hh,hr,he,hb,a.hy]

lemma pos_outer {u : ℝ} (hu : π/3 < u) (hv : u ≤ π/2) :
    A*cos u+(y-1)*sin u+K*|u-shift A y| < 3*q := by
  rw [abs_of_nonneg (by linarith [a.shift_range.2,Real.pi_pos] : 0 ≤ u-shift A y)]
  have hs := steeper a.num_lower (show y-1 ≤ 0 by linarith [a.num_y]) hu hv
  linarith only [hs,shift_mul A y,K_pi,q_identity]

lemma neg_outer {u : ℝ} (hu : π/3 < u) (hv : u ≤ π/2) :
    A*cos u+(-y-1)*sin u+K*(u+shift A y) < 3*q := by
  have hs := steeper a.num_lower (show -y-1 ≤ 0 by linarith [a.hy]) hu hv
  linarith only [hs,shift_mul A y,K_pi,q_identity,a.upper]

end Arc
end
end Hex4
end

-- HexAngle.lean
section
/-! The projection estimate, including obtuse normals and equality cases. -/
namespace Hex4
noncomputable section
open Real

lemma Arc.obtuse {A x y t : ℝ} (a : Arc A y)
    (hc : 2*h*y ≤ x) (hp : 2*h-D ≤ x*cos t+y*sin t)
    (hu : π/2 ≤ t) (hv : t ≤ π) :
    x*cos t+(y-1)*sin t + K*|t-shift A y| < 3*q := by
  let z := t - π/2
  have hz : 0 ≤ z := sub_nonneg.mpr hu
  have hz' : z ≤ π/2 := by unfold z; linarith
  have ht : t = π/2 + z := by unfold z; ring
  have cs : cos t = -sin z := by
    rw [ht, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  have sn : sin t = cos z := by
    rw [ht, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  rw [cs,sn] at hp
  have hx : 0 ≤ x := (mul_nonneg (by linarith [h_pos] : 0 ≤ 2*h) a.hy).trans hc
  have hz₁ : z ≤ π/6 := by
    by_contra! hn
    have hc' := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) hn.le
    have hs' := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      hz' hn.le
    rw [show cos (π/6) = h from Real.cos_pi_div_six] at hc'
    rw [Real.sin_pi_div_six] at hs'
    linarith only [hp,hc, mul_le_mul_of_nonneg_left hc' a.hy,
      mul_le_mul_of_nonneg_left hs' hx, h_bounds.1, D_bounds.2]
  have hy : 41/100 < y := by
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi hz (by linarith [Real.pi_pos])
    linarith only [hp,mul_nonneg hx hs,
      mul_le_mul_of_nonneg_left (Real.cos_le_one z) a.hy,h_bounds.1,D_bounds.2]
  have hx₁ : 70/100 < x := by nlinarith only [hc,h_bounds.1,hy]
  have hm : K-h*x ≤ 21/100 := by nlinarith only [K_bounds.2,h_bounds.1,hx₁]
  have he : (K-h*x)*z ≤ 111/1000 := by
    linarith only [mul_le_mul_of_nonneg_right hm hz, hz₁, Real.pi_lt_d2]
  rw [abs_of_nonneg (by linarith [a.shift_range.2,Real.pi_pos] : 0 ≤ t-shift A y),cs,sn]
  have e := mul_le_mul_of_nonneg_left (small_sin_floor hz hz₁) hx
  have e' := mul_le_mul_of_nonneg_left (small_cos_floor hz hz₁)
    (show 0 ≤ 1-y by linarith [a.num_y])
  have e'' := congrArg (fun v => K*v) ht
  linarith only [e,e',e'',he,K_pi,shift_mul A y,q_identity,a.num_lower,q_bounds.2]

def Sharp (x A y t b : ℝ) : Prop :=
  b + K*|t-shift A y| ≤ 3*q ∧
    (b + K*|t-shift A y| = 3*q → x = A ∧ Special A y t)

lemma sharp_of_lt {x A y t b : ℝ} (hb : b+K*|t-shift A y| < 3*q) :
    Sharp x A y t b := ⟨hb.le,fun he => (hb.ne he).elim⟩

lemma sharp_of_dot {x A y t b c : ℝ} (hx : x ≤ A) (hc : 0 < cos t)
    (hb : b ≤ x*cos t+c)
    (h : A*cos t+c + K*|t-shift A y| ≤ 3*q ∧
      (A*cos t+c + K*|t-shift A y| = 3*q → Special A y t)) :
    Sharp x A y t b := by
  have hm := mul_le_mul_of_nonneg_right hx hc.le
  refine ⟨by linarith [h.1],fun he => ⟨?_,h.2 (by linarith [h.1])⟩⟩
  by_contra! hh
  linarith [mul_lt_mul_of_pos_right (lt_of_le_of_ne hx hh) hc,h.1]

lemma Arc.sharp_pos {A x y t b : ℝ} (a : Arc A y) (hx : x ≤ A)
    (hu : 0 ≤ t) (hv : t ≤ π/2)
    (hb : b ≤ x*cos t+y*sin t-(h*cos t+|sin t|/2))
    (hb' : b ≤ x*cos t+y*sin t-|sin t|) : Sharp x A y t b := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hu (by linarith [Real.pi_pos])
  rw [abs_of_nonneg hs] at hb hb'
  rcases le_or_gt t (π/3) with he|he
  · have hc : 0 < cos t := by linarith [cos_floor hu he]
    refine sharp_of_dot (c := y*sin t-(h*cos t+sin t/2)) hx hc (by linarith) ?_
    rw [show A*cos t+(y*sin t-(h*cos t+sin t/2)) = (A-h)*cos t+(y-1/2)*sin t by ring]
    exact a.pos_inner hu he
  have hc := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) hv
  exact sharp_of_lt (by linarith only [hb',a.pos_outer he hv,mul_le_mul_of_nonneg_right hx hc])

lemma Arc.sharp_neg {A x y u b : ℝ} (a : Arc A y) (hx : x ≤ A)
    (hu : 0 < u) (hv : u ≤ π/2)
    (hb : b ≤ x*cos (-u)+y*sin (-u)-(h*cos (-u)+|sin (-u)|/2))
    (hb' : b ≤ x*cos (-u)+y*sin (-u)-|sin (-u)|) : Sharp x A y (-u) b := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hu.le (by linarith [Real.pi_pos])
  rw [Real.cos_neg,Real.sin_neg, abs_neg,abs_of_nonneg hs] at hb hb'
  have heq : |-u-shift A y| = u+shift A y := by
    rw [abs_of_nonpos (by linarith [a.shift_range.1] : -u-shift A y ≤ 0)]
    ring
  rcases le_or_gt u (π/3) with he|he
  · have hc : 0 < cos (-u) := by rw [cos_neg]; linarith [cos_floor hu.le he]
    refine sharp_of_dot (c := -y*sin u-(h*cos u+sin u/2)) hx hc
      (by rw [Real.cos_neg]; linarith) ?_
    rw [Real.cos_neg,heq,
      show A*cos u+(-y*sin u-(h*cos u+sin u/2)) = (A-h)*cos u-(y+1/2)*sin u by ring]
    exact a.neg_inner hu he
  have hc := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) hv
  apply sharp_of_lt
  rw [heq]
  linarith only [hb',a.neg_outer he hv,mul_le_mul_of_nonneg_right hx hc]

theorem angle_bound {A x y t b : ℝ} (a : Arc A y) (hx : x ≤ A)
    (hc : 2*h*y ≤ x) (hp : h-D ≤ b) (hu : -π ≤ t) (hv : t ≤ π)
    (hb₀ : b ≤ x*cos t+y*sin t-h)
    (hb : b ≤ x*cos t+y*sin t-(h*cos t+|sin t|/2))
    (hb' : b ≤ x*cos t+y*sin t-|sin t|) : Sharp x A y t b := by
  have hl : 2*h-D ≤ x*cos t+y*sin t := by linarith
  rcases le_or_gt 0 t with ht|ht
  · rcases le_total t (π/2) with hh|hh
    · exact a.sharp_pos hx ht hh hb hb'
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi ht hv
    rw [abs_of_nonneg hs] at hb'
    exact sharp_of_lt (by linarith only [hb',a.obtuse hc hl hh hv])
  let u := -t
  have hz : 0 < u := neg_pos.mpr ht
  have hz' : u ≤ π := by dsimp [u]; linarith
  have he : t = -u := (neg_neg t).symm
  rw [he] at hb hb' hl ⊢
  have hs : u ≤ π/2 := by
    by_contra! hn
    rw [Real.cos_neg,Real.sin_neg] at hl
    have hh := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) hz' hn.le
    rw [Real.cos_pi_div_two] at hh
    have ha := (mul_nonneg (by linarith [h_pos] : 0 ≤ 2*h) a.hy).trans hc
    linarith only [hl,mul_nonpos_of_nonneg_of_nonpos ha hh,
      mul_nonneg a.hy (Real.sin_nonneg_of_nonneg_of_le_pi hz.le hz'),h_bounds.1,D_bounds.2]
  exact a.sharp_neg hx hz hs hb hb'

end
end Hex4
end

-- HWorldSep.lean
section
/-! Full-dimensional convex hexagons with disjoint interiors admit a weak
separating line. Normalize its linear functional to a unit direction. -/

namespace Hex4
open Real Set
noncomputable section

private lemma mix_bound {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1)
    (hx : |x| ≤ h) (hy : |y| ≤ h) : |a*x+b*y| ≤ h := by
  calc
    _ ≤ |a*x| + |b*y| := abs_add_le _ _
    _ = a*|x| + b*|y| := by rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    _ ≤ a*h + b*h := add_le_add (mul_le_mul_of_nonneg_left hx ha)
      (mul_le_mul_of_nonneg_left hy hb)
    _ = h := by rw [← add_mul,hs,one_mul]

lemma Tile.convex_body (w : Tile) : Convex ℝ w.body := by
  intro p hp r hr a b ha hb hs
  have ed : a • p + b • r - w.c = a • (p-w.c) + b • (r-w.c) := by
    rw [smul_sub,smul_sub]
    have c : a • w.c + b • w.c = w.c := by rw [← add_smul,hs,one_smul]
    rw [sub_add_sub_comm,c]
  have ex (u v : ℝ × ℝ) : X w.θ (a • u + b • v) = a*X w.θ u + b*X w.θ v := by
    simp only [X,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  have ey (u v : ℝ × ℝ) : Y w.θ (a • u + b • v) = a*Y w.θ u + b*Y w.θ v := by
    simp only [Y,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  change shell (X w.θ _) (Y w.θ _)
  rw [ed,ex,ey]
  obtain ⟨hp₁,hp₂,hp₃⟩ := hp
  obtain ⟨hr₁,hr₂,hr₃⟩ := hr
  refine ⟨mix_bound ha hb hs hp₁ hr₁,?_,?_⟩
  · convert mix_bound ha hb hs hp₂ hr₂ using 2
    ring
  · convert mix_bound ha hb hs hp₃ hr₃ using 2
    ring

lemma Tile.center_interior (w : Tile) : w.c ∈ interior w.body := by
  let f (p : ℝ × ℝ) := X w.θ (p-w.c)
  let g (p : ℝ × ℝ) := Y w.θ (p-w.c)
  let S := {p | |f p| < h ∧ |f p/2+h*g p| < h ∧ |f p/2-h*g p| < h}
  refine mem_interior.mpr ⟨S,?_,?_,?_⟩
  · exact fun _ hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
  · have hf : Continuous f := by unfold f X; fun_prop
    have hg : Continuous g := by unfold g Y; fun_prop
    exact (isOpen_lt hf.abs continuous_const).inter
      ((isOpen_lt (by fun_prop : Continuous (fun p => |f p/2+h*g p|)) continuous_const).inter
        (isOpen_lt (by fun_prop : Continuous (fun p => |f p/2-h*g p|)) continuous_const))
  · simp [S,f,g,X,Y,h_pos]

private lemma unit_angle {x y : ℝ} (hxy : x^2+y^2 = 1) :
    ∃ a : ℝ, cos a = x ∧ sin a = y := by
  have ⟨hl,hu⟩ := abs_le_of_sq_le_sq' (a := x) (b := 1)
    (by nlinarith [sq_nonneg y]) (by norm_num)
  have hcos := Real.cos_arccos hl hu
  have hsin : sin (arccos x) = |y| := by
    rw [Real.sin_arccos, show 1-x^2 = y^2 by linarith, Real.sqrt_sq_eq_abs]
  rcases le_total 0 y with hy|hy
  · exact ⟨arccos x,hcos,hsin.trans (abs_of_nonneg hy)⟩
  · exact ⟨-arccos x,by rw [cos_neg,hcos],by rw [sin_neg,hsin,abs_of_nonpos hy,neg_neg]⟩

private lemma normal_dir (f : (ℝ × ℝ) →L[ℝ] ℝ) {p q : ℝ × ℝ} (hlt : f p < f q) :
    ∃ a d : ℝ, 0 < d ∧ ∀ z, f z = d * X a z := by
  let b := f (1,0)
  let c := f (0,1)
  have ev (z : ℝ × ℝ) : f z = z.1*b+z.2*c := by
    calc
      _ = f (z.1 • ((1,0):ℝ × ℝ) + z.2 • ((0,1):ℝ × ℝ)) :=
        congrArg f (by ext <;> simp)
      _ = _ := by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have hpos : 0 < b^2+c^2 := by
    by_contra! neg
    have hb : b = 0 := by nlinarith [sq_nonneg c]
    have hc : c = 0 := by nlinarith [sq_nonneg b]
    rw [ev p,ev q,hb,hc] at hlt
    linarith
  let d := √(b^2+c^2)
  have hd : 0 < d := sqrt_pos.mpr hpos
  have hsq : d^2 = b^2+c^2 := sq_sqrt hpos.le
  have hunit : (b/d)^2+(c/d)^2=1 := by field_simp; linarith
  obtain ⟨a,hb,hc⟩ := unit_angle hunit
  refine ⟨a,d,hd,fun z => ?_⟩
  rw [ev z,X,hb,hc]
  field_simp

theorem separate (u v : Tile) (hd : Disjoint (interior u.body) (interior v.body)) :
    ∃ a : ℝ, 0 ≤ low u a + low v (a+π) := by
  obtain ⟨f,k,hv,hu⟩ := geometric_hahn_banach_open_open v.convex_body.interior
    isOpen_interior u.convex_body.interior isOpen_interior hd.symm
  obtain ⟨a,d,hpos,he⟩ := normal_dir f ((hv _ v.center_interior).trans (hu _ u.center_interior))
  have hU : u.body ⊆ {z | k ≤ f z} := by
    refine subset_closure.trans ?_
    rw [← u.convex_body.closure_interior_eq_closure_of_nonempty_interior ⟨_,u.center_interior⟩]
    exact closure_minimal (fun z hz => (hu z hz).le) (isClosed_le continuous_const f.continuous)
  have hV : v.body ⊆ {z | f z ≤ k} := by
    refine subset_closure.trans ?_
    rw [← v.convex_body.closure_interior_eq_closure_of_nonempty_interior ⟨_,v.center_interior⟩]
    exact closure_minimal (fun z hz => (hv z hz).le) (isClosed_le f.continuous continuous_const)
  have h₁ : k/d ≤ low u a := by
    apply le_csInf (s := X a '' u.body) ⟨_, u.c, interior_subset u.center_interior, rfl⟩
    rintro _ ⟨p,hp,rfl⟩
    rw [div_le_iff₀ hpos,mul_comm,← he]
    exact hU hp
  have h₂ : -(k/d) ≤ low v (a+π) := by
    apply le_csInf (s := X (a+π) '' v.body) ⟨_, v.c, interior_subset v.center_interior, rfl⟩
    rintro _ ⟨p,hp,rfl⟩
    have hn : X (a+π) p = -X a p := by
      rw [X,X,cos_add_pi,sin_add_pi]
      ring
    rw [hn,neg_le_neg_iff, le_div_iff₀ hpos,mul_comm,← he]
    exact hV hp
  exact ⟨a,by linarith⟩

end
end Hex4
end

-- HWorldFrame.lean
section
/-! Choose the outward-facing one of the six facet normals by maximizing
its scalar product with the center. -/

namespace Hex4
open Real Set
noncomputable section

private lemma X_next (a : ℝ) (p : ℝ × ℝ) :
    X (a+π/3) p = X a p/2 + h*Y a p := by
  unfold X Y h
  rw [cos_add, sin_add, cos_pi_div_three, sin_pi_div_three]
  ring

private lemma X_prev (a : ℝ) (p : ℝ × ℝ) :
    X (a-π/3) p = X a p/2 - h*Y a p := by
  unfold X Y h
  rw [cos_sub, sin_sub, cos_pi_div_three, sin_pi_div_three]
  ring

private lemma Y_next (a : ℝ) (p : ℝ × ℝ) :
    Y (a+π/3) p = Y a p/2 - h*X a p := by
  unfold X Y h
  rw [cos_add, sin_add, cos_pi_div_three, sin_pi_div_three]
  ring

private lemma shell_turn (x y : ℝ) :
    shell (x/2+h*y) (y/2-h*x) ↔ shell x y := by
  unfold shell
  rw [show (x/2+h*y)/2 + h*(y/2-h*x) = -(x/2-h*y) by linear_combination -x*h_sq,
      show (x/2+h*y)/2 - h*(y/2-h*x) = x by linear_combination x*h_sq, abs_neg]
  exact ⟨fun u => ⟨u.2.2,u.1,u.2.1⟩,fun u => ⟨u.2.1,u.2.2,u.1⟩⟩

lemma Tile.body_next (c : ℝ × ℝ) (a : ℝ) :
    (Tile.mk c (a+π/3)).body = (Tile.mk c a).body := by
  ext p
  change shell (X (a+π/3) (p-c)) (Y (a+π/3) (p-c)) ↔ shell (X a (p-c)) (Y a (p-c))
  rw [X_next,Y_next,shell_turn]

lemma Tile.aligned (w : Tile) :
    ∃ θ : ℝ, (Tile.mk w.c θ).body = w.body ∧ 2*h*|Y θ w.c| ≤ X θ w.c := by
  let a (i : ℕ) := w.θ + (i:ℝ)*(π/3)
  have a_step (i : ℕ) : a (i+1) = a i + π/3 := by
    simp only [a,Nat.cast_add,Nat.cast_one]
    ring
  have a_zero : a 0 = w.θ := by simp [a]
  have a_five : a 5 = a 0 - π/3 + 2*π := by
    norm_num [a]
    ring
  have periodic (z : ℝ) : X (z + 2*π) w.c = X z w.c := by
    rw [X, X, cos_add_two_pi, sin_add_two_pi]
  have bodies (i : ℕ) : (Tile.mk w.c (a i)).body = w.body := by
    induction i with
    | zero => rw [a_zero]
    | succ i ih => rw [a_step,Tile.body_next,ih]
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image (Finset.range 6)
    (fun j => X (a j) w.c) (by simp)
  have hi' := Finset.mem_range.mp hi
  have hf : X (a i + π/3) w.c ≤ X (a i) w.c := by
    by_cases he : i = 5
    · rw [he, show a 5 + π/3 = a 0 + 2*π by rw [a_five]; ring, periodic]
      exact hmax 0 (by simp) |>.trans_eq (by rw [he])
    · rw [← a_step]
      exact hmax _ (Finset.mem_range.mpr (by omega))
  have hb : X (a i - π/3) w.c ≤ X (a i) w.c := by
    by_cases he : i = 0
    · have e := hmax 5 (by simp)
      rw [a_five,periodic] at e
      rw [he] at e ⊢
      exact e
    · rw [show a i - π/3 = a (i-1) by
        have e := a_step (i-1)
        rw [Nat.sub_add_cancel (by omega)] at e
        exact sub_eq_of_eq_add e]
      exact hmax _ (Finset.mem_range.mpr (by omega))
  rw [X_next] at hf
  rw [X_prev] at hb
  refine ⟨a i,bodies i,?_⟩
  rcases le_total 0 (Y (a i) w.c) with e|e
  · rw [abs_of_nonneg e]
    linarith
  · rw [abs_of_nonpos e]
    linarith

end
end Hex4
end

-- HWorldExact.lean
section
/-! Express a contained tile in a canonical frame. The sign records whether
we reflected the second body coordinate. All projection bounds refer to
the original world direction. -/

namespace Hex4
open Real Set
noncomputable section

private lemma shell_disk {x y : ℝ} (he : x^2 + y^2 ≤ h^2) : shell x y := by
  have hp : (x/2+h*y)^2 + (-h*x+y/2)^2 = x^2+y^2 := by
    linear_combination (x^2+y^2)*h_sq
  have hm : (x/2-h*y)^2 + (h*x+y/2)^2 = x^2+y^2 := by
    linear_combination (x^2+y^2)*h_sq
  exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg y]) h_pos.le,
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (-h*x+y/2)]) h_pos.le,
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (h*x+y/2)]) h_pos.le⟩

private lemma shell_corner {x y : ℝ} (hx : |x| ≤ h) (hy : |y| ≤ 1/2) : shell x y := by
  obtain ⟨hl,hu⟩ := abs_le.mp hy
  obtain ⟨hl',hu'⟩ := abs_le.mp hx
  have h₁ := mul_le_mul_of_nonneg_left hl h_pos.le
  have h₂ := mul_le_mul_of_nonneg_left hu h_pos.le
  exact ⟨hx,abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma low_at {w : Tile} {θ x y : ℝ}
    (hb : (Tile.mk w.c θ).body = w.body) (a : ℝ) (hs : shell x y) :
    low w a ≤ X a w.c + x*cos (a-θ) + y*sin (a-θ) := by
  have hp := mem_world (Tile.mk w.c θ) hs
  rw [hb] at hp
  have ht := low_le w a hp
  change low w a ≤ X a (w.c + world θ x y) at ht
  rw [X_add, X_turn θ a (world θ x y), X_world, Y_world] at ht
  exact ht.trans_eq (by ring)

private lemma low_support {w : Tile} {θ : ℝ}
    (hb : (Tile.mk w.c θ).body = w.body) (a : ℝ) :
    low w a ≤ X a w.c - h ∧
    low w a ≤ X a w.c - (h*cos (a-θ)+|sin (a-θ)|/2) ∧
    low w a ≤ X a w.c - |sin (a-θ)| := by
  have hh : |-h| ≤ h := by rw [abs_neg, abs_of_pos h_pos]
  have hu := low_at hb a (shell_corner hh (by norm_num : |(1/2:ℝ)| ≤ 1/2))
  have hd := low_at hb a (shell_corner hh (by norm_num : |(-1/2:ℝ)| ≤ 1/2))
  have hv := low_at hb a (show shell 0 1 by simp [shell,h_pos.le,abs_of_pos h_pos])
  have hw := low_at hb a (show shell 0 (-1) by simp [shell,h_pos.le,abs_of_pos h_pos])
  constructor
  · have hs : shell (-h*cos (a-θ)) (-h*sin (a-θ)) := by
      apply shell_disk
      exact le_of_eq (by linear_combination h^2 * sin_sq_add_cos_sq (a-θ))
    have hl := low_at hb a hs
    linear_combination hl - h * sin_sq_add_cos_sq (a-θ)
  · rcases le_total 0 (sin (a-θ)) with h₁|h₁
    · rw [abs_of_nonneg h₁]
      constructor <;> linarith
    · rw [abs_of_nonpos h₁]
      constructor <;> linarith

private lemma signed_angle (z : ℝ) {ε : ℝ} (hε : ε=1 ∨ ε= -1) :
    ∃ t : ℝ, -π ≤ t ∧ t ≤ π ∧ cos t = cos z ∧ sin t = ε*sin z ∧
      (∀ s : ℝ, cos (z-ε*s) = cos (t-s)) ∧ (∀ s : ℝ, sin (z-ε*s) = ε*sin (t-s)) := by
  obtain ⟨n,⟨hl,hu⟩,_⟩ := existsUnique_sub_zsmul_mem_Ico
    (show (0:ℝ) < 2*π by positivity) (ε*z) (-π)
  rw [zsmul_eq_mul] at hl hu
  refine ⟨ε*z - (n:ℝ)*(2*π),hl,by linarith,?_,?_,?_,?_⟩
  · rw [cos_sub_int_mul_two_pi]
    rcases hε with rfl|rfl <;> simp
  · rw [sin_sub_int_mul_two_pi]
    rcases hε with rfl|rfl <;> simp
  · intro s
    rw [sub_right_comm (ε*z) ((n:ℝ)*(2*π)), cos_sub_int_mul_two_pi]
    rcases hε with rfl|rfl
    · simp
    · rw [show -1*z-s = -(z- -1*s) by ring, cos_neg]
  · intro s
    rw [sub_right_comm (ε*z) ((n:ℝ)*(2*π)), sin_sub_int_mul_two_pi]
    rcases hε with rfl|rfl
    · simp
    · rw [show -1*z-s = -(z- -1*s) by ring, sin_neg]
      ring

private lemma shell_reflect {ε : ℝ} (hε : ε=1 ∨ ε= -1) (x y : ℝ) :
    shell x (ε*y) ↔ shell x y := by
  rcases hε with rfl|rfl
  · rw [one_mul]
  · rw [neg_one_mul, shell, shell, mul_neg, ← sub_eq_add_neg, sub_neg_eq_add]
    exact and_congr_right (fun _ => and_comm)

theorem canonical_exact {w : Tile} {r : ℝ} (hf : Fits w r) :
    ∃ x y θ ε : ℝ, (ε=1 ∨ ε= -1) ∧ 0 ≤ y ∧ 2*h*y ≤ x ∧
      (x+h)^2+(y+1/2)^2 ≤ r^2 ∧
      (∀ p, p ∈ w.body ↔ shell (X θ p - x) (ε*Y θ p - y)) ∧
      ∀ a, ∃ t : ℝ, -π ≤ t ∧ t ≤ π ∧
        (∀ s : ℝ, cos (a-θ-ε*s) = cos (t-s)) ∧
        (∀ s : ℝ, sin (a-θ-ε*s) = ε*sin (t-s)) ∧
        low w a ≤ x*cos t + y*sin t - h ∧
        low w a ≤ x*cos t + y*sin t - (h*cos t + |sin t|/2) ∧
        low w a ≤ x*cos t + y*sin t - |sin t| := by
  obtain ⟨θ,hb,hc⟩ := w.aligned
  obtain ⟨ε,hε,hy⟩ : ∃ ε : ℝ, (ε=1 ∨ ε= -1) ∧ Y θ w.c = ε*|Y θ w.c| := by
    rcases le_total 0 (Y θ w.c) with he|he
    · exact ⟨1,Or.inl rfl,by rw [one_mul,abs_of_nonneg he]⟩
    · exact ⟨-1,Or.inr rfl,by rw [neg_one_mul,abs_of_nonpos he,neg_neg]⟩
  refine ⟨X θ w.c,|Y θ w.c|,θ,ε,hε,abs_nonneg _,hc,?_,?_,?_⟩
  · have hs : shell h (ε/2) :=
      shell_corner (by rw [abs_of_pos h_pos]) (by rcases hε with rfl|rfl <;> norm_num)
    have hp : w.c + world θ h (ε/2) ∈ w.body := by
      rw [← hb]
      exact mem_world (Tile.mk w.c θ) hs
    have hu := hf _ hp
    have he : Y θ w.c + ε/2 = ε*(|Y θ w.c|+1/2) := by linarith only [hy]
    rw [← XY_sq θ, X_add, Y_add, X_world, Y_world, he, mul_pow,
      show ε^2=1 by rcases hε with rfl|rfl <;> norm_num, one_mul] at hu
    exact hu
  · intro p
    rw [← hb]
    change shell (X θ (p-w.c)) (Y θ (p-w.c)) ↔ _
    have ne : ε*Y θ w.c = |Y θ w.c| := by
      rcases hε with rfl|rfl <;> linarith only [hy]
    rw [X_sub, Y_sub, ← ne, ← mul_sub, shell_reflect hε]
  · intro a
    obtain ⟨t,hl,hu,hco,hsi,hangle,hsine⟩ := signed_angle (a-θ) hε
    have hm : X a w.c = X θ w.c*cos t + |Y θ w.c| * sin t := by
      rw [X_turn θ a, hco, hsi]
      linear_combination sin (a-θ) * hy
    have hs := low_support hb a
    have hab : |sin t| = |sin (a-θ)| := by
      rw [hsi,abs_mul,show |ε| = 1 by rcases hε with rfl|rfl <;> norm_num,one_mul]
    refine ⟨t,hl,hu,hangle,hsine,?_⟩
    rw [← hm,hco,hab]
    exact hs

end
end Hex4
end

-- HexMark.lean
section
/-! Each tile receives a direction, with a bound for every separating normal. -/
namespace Hex4
noncomputable section
open Real

structure Mark (w : Tile) (r : ℝ) where
  x : ℝ
  y : ℝ
  A : ℝ
  θ : ℝ
  ε : ℝ
  parity : ε = 1 ∨ ε = -1
  arc : Arc A y
  inDisk : (x+h)^2+(y+1/2)^2 ≤ r^2
  body : ∀ p, p ∈ w.body ↔ shell (X θ p - x) (ε*Y θ p - y)
  projection : ∀ a, low w a ≤ D-h ∧
      (h-D ≤ low w a → ∃ t : ℝ,
        cos (a-(θ+ε*shift A y)) = cos (ε*(t-shift A y)) ∧
        sin (a-(θ+ε*shift A y)) = sin (ε*(t-shift A y)) ∧
        Sharp x A y t (low w a))

lemma mark_exists {w : Tile} {r : ℝ} (hr : 0 ≤ r) (hR : r ≤ R)
    (hf : Fits w r) : Nonempty (Mark w r) := by
  obtain ⟨x,y,θ,ε,hε,hy,hc,hv,hb,hn⟩ := canonical_exact hf
  have hv' := hv.trans (pow_le_pow_left₀ hr hR 2)
  obtain ⟨A,hx,a⟩ := reach_arc hy hc hv'
  refine ⟨⟨x,y,A,θ,ε,hε,a,hv,hb,?_⟩⟩
  intro m
  obtain ⟨t,ht,ht',hc',hs',hl,h₁,h₂⟩ := hn m
  refine ⟨by linarith only [hl,center_dot_le hy hc hv' t],fun hp =>
    ⟨t,?_,?_,angle_bound a hx hc hp ht ht' hl h₁ h₂⟩⟩
  · rw [← sub_sub, hc']
    rcases hε with rfl|rfl <;> simp only [one_mul,neg_one_mul,Real.cos_neg]
  · rw [← sub_sub, hs']
    rcases hε with rfl|rfl <;> simp only [one_mul,neg_one_mul,Real.sin_neg]

namespace Mark
variable {w v : Tile} {r : ℝ}

def angle (m : Mark w r) : ℝ := m.θ + m.ε*shift m.A m.y

def Hit (m : Mark w r) (d : ℝ) : Prop :=
  m.x = m.A ∧ ∃ t, Special m.A m.y t ∧ d = m.ε*(t-shift m.A m.y)

lemma hit_lower (m : Mark w r) {d : ℝ} (hh : m.Hit d) (hr : 0 ≤ r) : R ≤ r := by
  have hi := m.inDisk
  rw [hh.1,m.arc.eq] at hi
  nlinarith only [hi,hr]

lemma bound (m : Mark w r) (a : ℝ) (hp : h-D ≤ low w a) :
    ∃ d, cos (a-m.angle) = cos d ∧ sin (a-m.angle) = sin d ∧
    low w a + K*|d| ≤ 3*q ∧ (low w a + K*|d| = 3*q → m.Hit d) := by
  obtain ⟨t,hc,hs,ht⟩ := (m.projection a).2 hp
  refine ⟨_,hc,hs,?_⟩
  have he : |m.ε| = 1 := by rcases m.parity with he|he <;> rw [he] <;> norm_num
  rw [abs_mul,he,one_mul]
  refine ⟨ht.1,fun hh => ?_⟩
  exact ⟨(ht.2 hh).1,t,(ht.2 hh).2,rfl⟩

lemma gap (m : Mark w r) (n : Mark v r)
    (hd : Disjoint (interior w.body) (interior v.body)) :
    ∃ d e : ℝ, cos (m.angle-n.angle) = -cos (e-d) ∧
      sin (m.angle-n.angle) = -sin (e-d) ∧ |d|+|e| ≤ π/2 ∧
      (|d|+|e| = π/2 → m.Hit d ∧ n.Hit e) := by
  obtain ⟨a,ha⟩ := separate w v hd
  obtain ⟨d,cd,sd,bd,hd'⟩ := m.bound a
    (by linarith only [ha,(n.projection (a+π)).1])
  obtain ⟨e,ce,se,be,he'⟩ := n.bound (a+π)
    (by linarith only [ha,(m.projection a).1])
  have he : a+π-n.angle-(a-m.angle) = m.angle-n.angle+π := by ring
  refine ⟨d,e,?_,?_,?_,?_⟩
  · rw [Real.cos_sub e d,← ce,← cd,← se,← sd,← Real.cos_sub,he,
      Real.cos_add_pi,neg_neg]
  · rw [Real.sin_sub e d,← ce,← cd,← se,← sd,← Real.sin_sub,he,
      Real.sin_add_pi,neg_neg]
  · apply (mul_le_mul_iff_right₀ K_pos).mp
    linarith only [ha,bd,be,K_pi]
  · intro hh
    have he'': K*(|d|+|e|) = K*(π/2) := by rw [hh]
    exact ⟨hd' (by linarith only [ha,bd,be,K_pi,he'']),
      he' (by linarith only [ha,bd,be,K_pi,he''])⟩

lemma apart (m : Mark w r) (n : Mark v r)
    (hd : Disjoint (interior w.body) (interior v.body)) :
    cos (m.angle-n.angle) ≤ 0 := by
  obtain ⟨d,e,hc,_,hb,_⟩ := m.gap n hd
  rw [hc,neg_nonpos]
  exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith only [hb,le_abs_self d,neg_le_abs e])
    (by linarith only [hb,neg_le_abs d,le_abs_self e])

lemma right_angle (m : Mark w r) (n : Mark v r)
    (hd : Disjoint (interior w.body) (interior v.body))
    (h : cos (m.angle-n.angle) = 0) :
    ∃ d e : ℝ, m.Hit d ∧ n.Hit e ∧ |d|+|e| = π/2 ∧
      (sin (m.angle-n.angle) = 1 → 0 ≤ d ∧ e ≤ 0) ∧
      (sin (m.angle-n.angle) = -1 → d ≤ 0 ∧ 0 ≤ e) := by
  obtain ⟨d,e,hc,hs,hb,hh⟩ := m.gap n hd
  have he : e-d = -(π/2) ∨ e-d = π/2 := by
    have hl : -(π/2) ≤ e-d := by linarith only [hb,le_abs_self d,neg_le_abs e]
    have hu : e-d ≤ π/2 := by linarith only [hb,neg_le_abs d,le_abs_self e]
    rcases hl.eq_or_lt with ht|ht
    · exact Or.inl ht.symm
    rcases hu.eq_or_lt with ht'|ht'
    · exact Or.inr ht'
    linarith only [h,hc,Real.cos_pos_of_mem_Ioo (Set.mem_Ioo.mpr ⟨ht,ht'⟩)]
  have hbe : |d|+|e| = π/2 := by
    rcases he with he|he <;> linarith only [hb,he,le_abs_self d,neg_le_abs d,
      le_abs_self e,neg_le_abs e]
  refine ⟨d,e,(hh hbe).1,(hh hbe).2,hbe,?_,?_⟩
  · intro hs'
    rcases he with he|he
    · constructor <;> linarith only [hbe,he,le_abs_self d,neg_le_abs d,
        le_abs_self e,neg_le_abs e]
    rw [he,Real.sin_pi_div_two] at hs
    linarith only [hs,hs']
  · intro hs'
    rcases he with he|he
    · rw [he,Real.sin_neg,Real.sin_pi_div_two] at hs
      linarith only [hs,hs']
    constructor <;> linarith only [hbe,he,le_abs_self d,neg_le_abs d,
      le_abs_self e,neg_le_abs e]

end Mark
end
end Hex4
end

-- HexCycle.lean
section
/-! Four directions with pairwise nonpositive dot products are quarter turns
    of one another, in some cyclic order. -/
namespace Hex4
open Real

def Apart (f : Fin 4 → ℝ) : Prop := ∀ i j, i ≠ j → cos (f i - f j) ≤ 0

def Cycle (f : Fin 4 → ℝ) (i : Fin 4) : Prop :=
  ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧
    cos (f i-f (σ 1)) = 0 ∧ sin (f i-f (σ 1)) = 1 ∧
    cos (f i-f (σ 2)) = -1 ∧ sin (f i-f (σ 2)) = 0 ∧
    cos (f i-f (σ 3)) = 0 ∧ sin (f i-f (σ 3)) = -1

lemma dot_angles (x y z : ℝ) :
    cos (y-z) = cos (x-y)*cos (x-z)+sin (x-y)*sin (x-z) := by
  rw [← Real.cos_sub, show x-y-(x-z) = -(y-z) by ring, Real.cos_neg]

namespace Apart
variable {f : Fin 4 → ℝ} (h : Apart f)
include h

lemma prod_sine (i j k : Fin 4) (hj : i ≠ j) (hk : i ≠ k) (hjk : j ≠ k) :
    sin (f i-f j)*sin (f i-f k) ≤ 0 := by
  have ha := h j k hjk
  rw [dot_angles (f i)] at ha
  linarith only [ha,mul_nonneg_of_nonpos_of_nonpos (h i j hj) (h i k hk)]

lemma cycle_of_zero (σ : Equiv.Perm (Fin 4)) {i : Fin 4} (h0 : σ 0 = i)
    (hz : sin (f i-f (σ 2)) = 0) : Cycle f i := by
  subst i
  have c2 : cos (f (σ 0)-f (σ 2)) = -1 := by
    have he := Real.sin_sq_add_cos_sq (f (σ 0)-f (σ 2))
    rw [hz] at he
    nlinarith only [he,h _ _ (σ.injective.ne (show (0 : Fin 4) ≠ 2 by decide))]
  have cn : ∀ k : Fin 4, k ≠ 0 → k ≠ 2 →
      cos (f (σ 0)-f (σ k)) = 0 := by
    intro k hk hk'
    have ha := h _ _ (σ.injective.ne hk')
    rw [dot_angles (f (σ 0)),c2,hz] at ha
    linarith only [ha,h _ _ (σ.injective.ne hk.symm)]
  have c1 := cn 1 (by decide) (by decide)
  have c3 := cn 3 (by decide) (by decide)
  have s1 := Real.sin_sq_add_cos_sq (f (σ 0)-f (σ 1))
  have s3 := Real.sin_sq_add_cos_sq (f (σ 0)-f (σ 3))
  rw [c1] at s1
  rw [c3] at s3
  have ps := h.prod_sine (σ 0) (σ 1) (σ 3) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
  rcases le_total 0 (sin (f (σ 0)-f (σ 1))) with hp|hp
  · have ss : sin (f (σ 0)-f (σ 1)) = 1 := by nlinarith only [s1,hp]
    rw [ss] at ps
    exact ⟨σ,rfl,c1,ss,c2,hz,c3,by nlinarith only [s3,ps]⟩
  have ss : sin (f (σ 0)-f (σ 1)) = -1 := by nlinarith only [s1,hp]
  rw [ss] at ps
  have st : sin (f (σ 0)-f (σ 3)) = 1 := by nlinarith only [s3,ps]
  refine ⟨(Equiv.swap 1 3).trans σ,?_⟩
  simp only [Equiv.trans_apply,Equiv.swap_apply_left,Equiv.swap_apply_right,
    show Equiv.swap (1:Fin 4) 3 0 = 0 by decide, show Equiv.swap (1:Fin 4) 3 2 = 2 by decide]
  exact ⟨trivial,c3,st,c2,hz,c1,ss⟩

theorem cycle (i : Fin 4) : Cycle f i := by
  let σ := Equiv.swap i (0:Fin 4)
  have h0 : σ 0 = i := Equiv.swap_apply_right _ _
  let y := fun j : Fin 4 => sin (f i-f (σ j))
  have hp : ∀ j k : Fin 4, j ≠ 0 → k ≠ 0 → j ≠ k → y j*y k ≤ 0 := by
    intro j k hj hk hjk
    apply h.prod_sine _ _ _ _ _ (σ.injective.ne hjk)
    · rw [← h0]; exact σ.injective.ne hj.symm
    · rw [← h0]; exact σ.injective.ne hk.symm
  have hn := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg_of_nonpos_of_nonpos
      (hp 1 2 (by decide) (by decide) (by decide))
      (hp 2 3 (by decide) (by decide) (by decide)))
      (hp 3 1 (by decide) (by decide) (by decide))
  have hz : y 1*y 2*y 3 = 0 := by nlinarith only [hn]
  rcases mul_eq_zero.mp hz with hz|hz
  · rcases mul_eq_zero.mp hz with hz|hz
    · refine h.cycle_of_zero ((Equiv.swap 1 2).trans σ) ?_ ?_
      · simpa only [Equiv.trans_apply,show Equiv.swap (1:Fin 4) 2 0 = 0 by decide] using h0
      · simpa only [Equiv.trans_apply,Equiv.swap_apply_right] using hz
    exact h.cycle_of_zero σ h0 hz
  · refine h.cycle_of_zero ((Equiv.swap 2 3).trans σ) ?_ ?_
    · simpa only [Equiv.trans_apply,show Equiv.swap (2:Fin 4) 3 0 = 0 by decide] using h0
    · simpa only [Equiv.trans_apply,Equiv.swap_apply_left] using hz

end Apart
end Hex4
end

-- HexLower.lean
section
/-! The sharp lower bound, with arbitrary independent rotations allowed. -/
namespace Hex4
open Real

lemma marks_apart {r : ℝ} {W : Fin 4 → Tile}
    (disj : ∀ i j, i ≠ j → Disjoint (interior (W i).body) (interior (W j).body))
    (M : ∀ i, Mark (W i) r) : Apart (fun i => (M i).angle) :=
  fun i j hij => (M i).apart (M j) (disj i j hij)

theorem four_lower {r : ℝ} (hr : 0 ≤ r) (W : Fin 4 → Tile)
    (fits : ∀ i, Fits (W i) r)
    (disj : ∀ i j, i ≠ j → Disjoint (interior (W i).body) (interior (W j).body)) :
    R ≤ r := by
  rcases le_total R r with h|h
  · exact h
  let M := fun i => Classical.choice (mark_exists hr h (fits i))
  obtain ⟨σ,h0,hc,_⟩ := (marks_apart disj M).cycle 0
  have hn : 0 ≠ σ 1 := by rw [← h0] ; exact σ.injective.ne (by decide)
  obtain ⟨_,_,hh,_⟩ := (M 0).right_angle (M (σ 1)) (disj _ _ hn) hc
  exact (M 0).hit_lower hh hr

end Hex4
end

-- HModel.lean
section
/-! Recover the physical hexagons in the two equality cases. The second
case is unchanged by reflecting the chosen canonical coordinates. -/

namespace Hex4
open Real Set
noncomputable section

def Model (φ : ℝ) (i : Bool) : Set (ℝ × ℝ) :=
  if i then {p | shell (X φ p-D) (Y φ p)}
  else {p | shell (X (φ-π/6) p-h*(R-1)) (Y (φ-π/6) p - (R-1)/2)}

theorem Model_congr {φ ψ : ℝ} (hc : cos φ = cos ψ) (hs : sin φ = sin ψ)
    (i : Bool) : Model φ i = Model ψ i := by
  simp only [Model,X,Y,cos_sub,sin_sub,hc,hs]

private lemma reflected (x y : ℝ) : shell x (-y) ↔ shell x y := by
  rw [shell,shell,mul_neg,← sub_eq_add_neg,sub_neg_eq_add]
  exact and_congr_right (fun _ => and_comm)

private lemma reflected_turn (x y : ℝ) :
    shell (x/2+h*y) (h*x-y/2) ↔ shell x y := by
  unfold shell
  rw [show (x/2+h*y)/2 + h*(h*x-y/2) = x by linear_combination x*h_sq,
      show (x/2+h*y)/2 - h*(h*x-y/2) = -(x/2-h*y) by linear_combination -x*h_sq,
      abs_neg]
  exact ⟨fun e => ⟨e.2.1,e.1,e.2.2⟩,fun e => ⟨e.2.1,e.1,e.2.2⟩⟩

private lemma reflected_model (θ : ℝ) (p : ℝ × ℝ) :
    shell (X (θ-π/3) p-h*(R-1)) (Y (θ-π/3) p - (R-1)/2) ↔
      shell (X θ p-h*(R-1)) (-Y θ p-(R-1)/2) := by
  have hx : X (θ-π/3) p = X θ p/2 - h*Y θ p := by
    unfold X Y h
    rw [cos_sub, sin_sub, cos_pi_div_three, sin_pi_div_three]
    ring
  have hy : Y (θ-π/3) p = h*X θ p + Y θ p/2 := by
    unfold X Y h
    rw [cos_sub, sin_sub, cos_pi_div_three, sin_pi_div_three]
    ring
  have h₁ : X (θ-π/3) p-h*(R-1) =
      (X θ p-h*(R-1))/2 + h*(-Y θ p-(R-1)/2) := by rw [hx]; ring
  have h₂ : Y (θ-π/3) p-(R-1)/2 =
      h*(X θ p-h*(R-1)) - (-Y θ p-(R-1)/2)/2 := by
    rw [hy]
    linear_combination (R-1)*h_sq
  rw [h₁,h₂,reflected_turn]

theorem model_eq {w : Tile} {θ ε x y : ℝ} (he : ε=1 ∨ ε= -1)
    (hb : ∀ p, p ∈ w.body ↔ shell (X θ p - x) (ε*Y θ p - y))
    (hc : (x=D ∧ y=0) ∨ (x=h*(R-1) ∧ y=(R-1)/2)) :
    w.body = Model (θ+ε*shift x y) (decide (y=0)) := by
  ext p
  rw [hb]
  rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have hz : shift D 0 = 0 := by simp [shift]
    rw [hz,mul_zero,add_zero,sub_zero,decide_eq_true (rfl : (0:ℝ) = 0)]
    change shell (X θ p-D) (ε*Y θ p) ↔ shell (X θ p-D) (Y θ p)
    rcases he with rfl|rfl
    · rw [one_mul]
    · rw [neg_one_mul,reflected]
  · have hs : shift (h*(R-1)) ((R-1)/2) = π/6 := by
      apply mul_left_cancel₀ K_pos.ne'
      rw [shift_mul]
      have e := K_pi
      unfold q at e
      linarith only [e,contact]
    have hn : (R-1)/2 ≠ 0 := by linarith [R_bounds.1]
    rw [hs,decide_eq_false hn]
    change _ ↔ shell (X (θ+ε*(π/6)-π/6) p-h*(R-1)) (Y (θ+ε*(π/6)-π/6) p-(R-1)/2)
    rcases he with rfl|rfl
    · rw [one_mul, one_mul, add_sub_cancel_right]
    · rw [neg_one_mul,show θ+ -1*(π/6)-π/6 = θ-π/3 by ring, reflected_model]

end
end Hex4
end

-- HexEquality.lean
section
/-! Equality in the angular bounds forces the two extremal center types. -/
namespace Hex4
open Real
namespace Mark
variable {w v : Tile} {r : ℝ}

def Fixed (m : Mark w r) : Prop :=
  m.x = m.A ∧ ((m.x = D ∧ m.y = 0) ∨ (m.x = h*(R-1) ∧ m.y = (R-1)/2))

lemma fixed_of_hit (m : Mark w r) {d : ℝ} (hh : m.Hit d)
    (hs : m.ε*d ≤ 0) : m.Fixed := by
  obtain ⟨hx,t,ht,hd⟩ := hh
  refine ⟨hx,?_⟩
  rw [hx]
  rcases ht with ht|⟨_,ht⟩|⟨_,ht⟩
  · rw [hd,ht,← mul_assoc,← pow_two,
      show m.ε^2 = 1 by rcases m.parity with he|he <;> rw [he] <;> norm_num] at hs
    linarith only [hs,m.arc.shift_range.2,Real.pi_pos]
  · exact Or.inr ht
  · exact Or.inl ht

lemma fixed_of_two (m : Mark w r) {d e : ℝ} (hd : m.Hit d) (he : m.Hit e)
    (hp : 0 ≤ d) (hn : e ≤ 0) : m.Fixed := by
  rcases m.parity with hs|hs
  · exact m.fixed_of_hit he (by rw [hs,one_mul]; exact hn)
  · exact m.fixed_of_hit hd (by rw [hs,neg_one_mul]; linarith)

lemma fixed_body (m : Mark w r) (hf : m.Fixed) :
    w.body = Model m.angle (decide (m.y=0)) := by
  unfold angle
  rw [← hf.1]
  exact model_eq m.parity m.body hf.2

lemma hit_size (m : Mark w r) (hf : m.Fixed) {d : ℝ} (hh : m.Hit d) :
    |d| = if m.y = 0 then π/3 else π/6 := by
  obtain ⟨hx,t,ht,hd⟩ := hh
  rw [hd,abs_mul,show |m.ε| = 1 by rcases m.parity with he|he <;> rw [he] <;> norm_num,
    one_mul,← hx]
  rw [← hx] at ht
  have hr : 0 < (R-1)/2 := by linarith [R_bounds.1]
  rcases hf.2 with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [ite_eq_left h₂,h₁,h₂,show shift D 0 = 0 by simp [shift], sub_zero]
    rcases ht with ht|⟨_,_,ht⟩|⟨ht,_,_⟩
    · rw [ht,abs_of_pos (by positivity : 0 < π/3)]
    · linarith only [ht,hr,h₂]
    · rw [ht,abs_neg,abs_of_pos (by positivity : 0 < π/3)]
  have hs : shift (h*(R-1)) ((R-1)/2) = π/6 := by
    apply mul_left_cancel₀ K_pos.ne'
    rw [shift_mul]
    linarith only [contact,K_pi,q_identity]
  rw [ite_eq_right (by linarith only [h₂,hr] : m.y ≠ 0),h₁,h₂,hs]
  rcases ht with ht|⟨ht,_,_⟩|⟨_,_,ht⟩
  · rw [ht,show π/3-π/6 = π/6 by ring,abs_of_pos (by positivity : 0 < π/6)]
  · rw [ht,zero_sub,abs_neg,abs_of_pos (by positivity : 0 < π/6)]
  · linarith only [ht,h₂,hr]

lemma opposite_types (m : Mark w r) (n : Mark v r) (hm : m.Fixed) (hn : n.Fixed)
    (hd : Disjoint (interior w.body) (interior v.body))
    (hc : cos (m.angle-n.angle) = 0) : m.y = 0 ↔ n.y ≠ 0 := by
  obtain ⟨_,_,hi,hj,he,_⟩ := m.right_angle n hd hc
  rw [m.hit_size hm hi,n.hit_size hn hj] at he
  split_ifs at he with h₁ h₂ h₂
  · linarith [Real.pi_pos]
  · exact iff_of_true h₁ h₂
  · exact iff_of_false h₁ (not_not.mpr h₂)
  · linarith [Real.pi_pos]

end Mark

lemma all_fixed {r : ℝ} {W : Fin 4 → Tile}
    (disj : ∀ i j, i ≠ j → Disjoint (interior (W i).body) (interior (W j).body))
    (M : ∀ i, Mark (W i) r) (i : Fin 4) : (M i).Fixed := by
  obtain ⟨σ,h0,c1,s1,_,_,c3,s3⟩ := (marks_apart disj M).cycle i
  have h1 : i ≠ σ 1 := by rw [← h0]; exact σ.injective.ne (by decide)
  have h3 : i ≠ σ 3 := by rw [← h0]; exact σ.injective.ne (by decide)
  obtain ⟨_,_,hd,_,_,hs,_⟩ := (M i).right_angle (M (σ 1)) (disj _ _ h1) c1
  obtain ⟨_,_,he,_,_,_,ht⟩ := (M i).right_angle (M (σ 3)) (disj _ _ h3) c3
  exact (M i).fixed_of_two hd he (hs s1).1 (ht s3).1

lemma horizontal_exists {r : ℝ} {W : Fin 4 → Tile}
    (disj : ∀ i j, i ≠ j → Disjoint (interior (W i).body) (interior (W j).body))
    (M : ∀ i, Mark (W i) r) : ∃ i, (M i).y = 0 := by
  obtain ⟨σ,h0,hc,_⟩ := (marks_apart disj M).cycle 0
  have hn : 0 ≠ σ 1 := by rw [← h0]; exact σ.injective.ne (by decide)
  have ho := (M 0).opposite_types (M (σ 1)) (all_fixed disj M _) (all_fixed disj M _)
    (disj _ _ hn) hc
  by_cases h : (M (σ 1)).y = 0
  · exact ⟨σ 1,h⟩
  · exact ⟨0,ho.mpr h⟩

end Hex4
end

-- HexUnique.lean
section
/-! Physical uniqueness up to a common rotation and permutation. -/
namespace Hex4
open Real

lemma Model_congr_sub {θ φ δ : ℝ} (hc : cos (φ-θ) = cos δ)
    (hs : sin (φ-θ) = sin δ) (i : Bool) : Model θ i = Model (φ-δ) i := by
  apply Model_congr
  · conv_lhs => rw [show θ = φ-(φ-θ) by ring,Real.cos_sub,hc,hs]
    rw [Real.cos_sub]
  · conv_lhs => rw [show θ = φ-(φ-θ) by ring,Real.sin_sub,hc,hs]
    rw [Real.sin_sub]

theorem four_unique (W : Fin 4 → Tile) (fits : ∀ i, Fits (W i) R)
    (disj : ∀ i j, i ≠ j → Disjoint (interior (W i).body) (interior (W j).body)) :
    ∃ φ : ℝ, ∃ σ : Equiv.Perm (Fin 4),
      (W (σ 0)).body = Model φ true ∧
      (W (σ 1)).body = Model (φ-π/2) false ∧
      (W (σ 2)).body = Model (φ+π) true ∧
      (W (σ 3)).body = Model (φ+π/2) false := by
  let M := fun i => Classical.choice (mark_exists R_pos.le le_rfl (fits i))
  have fixed := all_fixed disj M
  obtain ⟨i,hi⟩ := horizontal_exists disj M
  obtain ⟨σ,h0,c1,s1,c2,s2,c3,s3⟩ := (marks_apart disj M).cycle i
  have h1 : i ≠ σ 1 := by rw [← h0]; exact σ.injective.ne (by decide)
  have h3 : i ≠ σ 3 := by rw [← h0]; exact σ.injective.ne (by decide)
  have hy1 := ((M i).opposite_types (M (σ 1)) (fixed _) (fixed _)
    (disj _ _ h1) c1).mp hi
  have hy3 := ((M i).opposite_types (M (σ 3)) (fixed _) (fixed _)
    (disj _ _ h3) c3).mp hi
  have c21 : cos ((M (σ 2)).angle-(M (σ 1)).angle) = 0 := by
    rw [dot_angles (M i).angle, c1,s2]
    ring
  have hy2 := ((M (σ 2)).opposite_types (M (σ 1)) (fixed _) (fixed _)
    (disj _ _ (σ.injective.ne (by decide))) c21).mpr hy1
  refine ⟨(M i).angle,σ,?_,?_,?_,?_⟩
  · rw [h0,(M i).fixed_body (fixed _),decide_eq_true hi]
  · rw [(M (σ 1)).fixed_body (fixed _),decide_eq_false hy1]
    exact Model_congr_sub (by rw [c1,Real.cos_pi_div_two]) (by rw [s1,Real.sin_pi_div_two]) _
  · rw [(M (σ 2)).fixed_body (fixed _),decide_eq_true hy2,← sub_neg_eq_add]
    exact Model_congr_sub (by rw [c2,Real.cos_neg,Real.cos_pi])
      (by rw [s2,Real.sin_neg,Real.sin_pi,neg_zero]) _
  · rw [(M (σ 3)).fixed_body (fixed _),decide_eq_false hy3,← sub_neg_eq_add]
    exact Model_congr_sub (by rw [c3,Real.cos_neg,Real.cos_pi_div_two])
      (by rw [s3,Real.sin_neg,Real.sin_pi_div_two]) _

end Hex4
end

-- HCapacity.lean
section
/-! A trigonometric bound for a family of nonacute directions. -/
namespace Hex4
open Real Finset
variable {n : ℕ}

lemma sum_cos_nn (f : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, cos (f i - f j) := by
  have e : (∑ i, ∑ j, cos (f i - f j)) =
      (∑ i, cos (f i))^2 + (∑ i, sin (f i))^2 := by
    simp_rw [cos_sub, sum_add_distrib, ← mul_sum, ← sum_mul, pow_two]
  rw [e]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The kernel 1 + 2 cos u + cos(2u) is nonpositive on the closed far
semicircle, takes value 4 at zero, and has nonnegative Fourier coefficients. -/
theorem direction_bound (f : Fin n → ℝ) (h : ∀ i j, i ≠ j → cos (f i - f j) ≤ 0) :
    n ≤ 4 := by
  have e (i j : Fin n) :
      1 + 2*cos (f i - f j) + cos (2*f i - 2*f j) ≤ if i = j then 4 else 0 := by
    split
    next he => rw [he,sub_self,sub_self,cos_zero]; norm_num
    next he =>
      rw [← mul_sub,cos_two_mul]
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg (h i j he)
        (show 0 ≤ 1 + cos (f i-f j) by linarith [neg_one_le_cos (f i-f j)])]
  have b : (∑ i, ∑ j, (1 + 2*cos (f i - f j) + cos (2*f i - 2*f j))) ≤
             ∑ i : Fin n, ∑ j : Fin n, if i = j then (4:ℝ) else 0 :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => e i j
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one,sum_ite_eq,mem_univ,ite_true] at b
  have h₂ := sum_cos_nn (fun i => 2*f i)
  have hn : (n:ℝ)^2 ≤ (n:ℝ)*4 := by linarith only [b,sum_cos_nn f,h₂]
  have r : (n:ℝ) ≤ 4 := by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  exact_mod_cast r

end Hex4
end

-- FourHexagons.lean
section
/-! Optimal radius, capacity and uniqueness for closed unit regular hexagons
with independent rotations and disjoint topological interiors. -/
namespace Hex4
open Real Set
noncomputable section
variable {n : ℕ} {r : ℝ} {W : Fin n → Tile}

/-- A physical packing, with arbitrary disk center. -/
def Packing (o : ℝ × ℝ) (r : ℝ) (W : Fin n → Tile) : Prop :=
  0 ≤ r ∧
  (∀ i, ∀ z ∈ (W i).body, (z.1-o.1)^2 + (z.2-o.2)^2 ≤ r^2) ∧
  ∀ i j, i ≠ j → Disjoint (interior (W i).body) (interior (W j).body)

def move (p : ℝ × ℝ) (w : Tile) : Tile := ⟨w.c + p,w.θ⟩

lemma move_mem (p : ℝ × ℝ) (w : Tile) (z : ℝ × ℝ) :
    z ∈ (move p w).body ↔ z-p ∈ w.body := by
  have e : z-(w.c+p) = z-p-w.c := by abel
  simp only [Tile.body,mem_ofPred_eq,move,e]

lemma unmove_inside (p : ℝ × ℝ) (w : Tile) {z : ℝ × ℝ}
    (e : z ∈ interior (move p w).body) : z-p ∈ interior w.body := by
  refine mem_interior.mpr ⟨(fun q => q+p) ⁻¹' interior (move p w).body,?_,
    isOpen_interior.preimage (continuous_id.add continuous_const),?_⟩
  · intro q h
    have h' : q+p ∈ (move p w).body := interior_subset h
    simpa using (move_mem p w (q+p)).mp h'
  · simpa only [Set.mem_preimage,sub_add_cancel] using e

lemma transport {o : ℝ × ℝ} (p : ℝ × ℝ) (h : Packing o r W) :
    Packing (o+p) r (fun i => move p (W i)) := by
  refine ⟨h.1,?_,?_⟩
  · intro i z hz
    have e := h.2.1 i (z-p) ((move_mem p (W i) z).mp hz)
    simp only [Prod.fst_sub,Prod.snd_sub] at e
    simp only [Prod.fst_add,Prod.snd_add]
    convert e using 1
    ring
  · intro i j hij
    rw [Set.disjoint_left]
    intro z ei ej
    exact Set.disjoint_left.mp (h.2.2 i j hij) (unmove_inside p _ ei) (unmove_inside p _ ej)

lemma centered {o : ℝ × ℝ} (h : Packing o r W) :
    (∀ i, Fits (move (-o) (W i)) r) ∧
    ∀ i j, i ≠ j → Disjoint (interior (move (-o) (W i)).body)
      (interior (move (-o) (W j)).body) := by
  have e := transport (-o) h
  rw [add_neg_cancel] at e
  refine ⟨?_,e.2.2⟩
  intro i z hz
  simpa using e.2.1 i z hz

theorem four_iff (o : ℝ × ℝ) (r : ℝ) :
    (∃ W : Fin 4 → Tile, Packing o r W) ↔ R ≤ r := by
  constructor
  · rintro ⟨W,h⟩
    exact four_lower h.1 _ (centered h).1 (centered h).2
  · intro h
    obtain ⟨W,hw,hd⟩ := four_upper
    have p : Packing 0 r W := by
      refine ⟨R_pos.le.trans h,?_,hd⟩
      intro i z hz
      simpa using (hw i z hz).trans (pow_le_pow_left₀ R_pos.le h 2)
    exact ⟨_,by simpa only [zero_add] using transport o p⟩

theorem least_radius (o : ℝ × ℝ) :
    IsLeast {r : ℝ | ∃ W : Fin 4 → Tile, Packing o r W} ((21 - Real.sqrt 145)/4) := by
  exact ⟨(four_iff o R).mpr le_rfl,fun r h => (four_iff o r).mp h⟩

theorem capacity_bound {o : ℝ × ℝ} (p : Packing o r W) (e : r ≤ R) : n ≤ 4 := by
  obtain ⟨hf,hd⟩ := centered p
  let M := fun i => Classical.choice (mark_exists p.1 e (hf i))
  exact direction_bound (fun i => (M i).angle) (fun i j hij => (M i).apart (M j) (hd i j hij))

theorem exact_capacity (o : ℝ × ℝ) :
    IsGreatest {n : ℕ | ∃ W : Fin n → Tile, Packing o R W} 4 := by
  refine ⟨(four_iff o R).mpr le_rfl,?_⟩
  rintro n ⟨W,h⟩
  exact capacity_bound h le_rfl

/-- Equality of the four actual point sets after recentering, a common
rotation and relabeling. The two model types alternate around the disk. -/
theorem unique_packing {o : ℝ × ℝ} {W : Fin 4 → Tile} (p : Packing o R W) :
    ∃ φ : ℝ, ∃ σ : Equiv.Perm (Fin 4),
      (∀ z, z ∈ (W (σ 0)).body ↔ z-o ∈ Model φ true) ∧
      (∀ z, z ∈ (W (σ 1)).body ↔ z-o ∈ Model (φ-π/2) false) ∧
      (∀ z, z ∈ (W (σ 2)).body ↔ z-o ∈ Model (φ+π) true) ∧
      (∀ z, z ∈ (W (σ 3)).body ↔ z-o ∈ Model (φ+π/2) false) := by
  obtain ⟨hf,hd⟩ := centered p
  obtain ⟨φ,σ,h₀,h₁,h₂,h₃⟩ := four_unique _ hf hd
  refine ⟨φ,σ,?_,?_,?_,?_⟩
  all_goals
    intro z
    first | rw [← h₀] | rw [← h₁] | rw [← h₂] | rw [← h₃]
    rw [move_mem,sub_neg_eq_add,sub_add_cancel]

end
end Hex4
end
