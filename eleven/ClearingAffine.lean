module
public import ClearingAngle
@[expose] public section

/-! ## Combining integer linear inequalities for eight sites

Each scalar coordinate is measured in millionths. A row is asserted
to be nonnegative. The support maximum uses an independently checked
polygon and the indicated angle interval for each site. -/
namespace ElevenPilot.Clearing
open Real Twelve Short
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

abbrev Index := Fin 8
abbrev Sites := Index → Square
abbrev Atlas := Index → Panel
abbrev Domain := Index → Bin

structure Weight where
  x : ℤ
  y : ℤ
  t : ℤ

def Weight.zero : Weight := ⟨0,0,0⟩
def Weight.plus (u v : Weight) : Weight := ⟨u.x+v.x,u.y+v.y,u.t+v.t⟩
def Weight.times (u : Weight) (k : ℤ) : Weight := ⟨k*u.x,k*u.y,k*u.t⟩
def Weight.value (u : Weight) (q : Square) (o : ℝ) : ℝ :=
  u.x*localX q+u.y*localY q+u.t*rot q o
def Weight.maxAt (u : Weight) (P : Panel) :=
  P.shape.peak (fun v => u.x*v.x+u.y*v.y) + max (u.t*P.bin.t) (u.t*P.bin.T)

@[simp] theorem Weight.value_zero (q : Square) (z : ℝ) :
    Weight.zero.value q z = 0 := by simp [value,zero]

theorem Weight.value_plus (u v : Weight) (q : Square) (o : ℝ) :
    (u.plus v).value q o = u.value q o + v.value q o := by
  simp only [value,plus]
  push_cast
  ring

theorem Weight.value_times (u : Weight) (k : ℤ) (q : Square) (o : ℝ) :
    (u.times k).value q o = k*u.value q o := by
  simp only [value,times]
  push_cast
  ring

theorem Weight.upper {P : Panel} {q : Square} {o : ℝ}
    (u : Weight) (h : P.Covers q o) :
    u.value q o ≤ u.maxAt P := by
  have c := Hull.Fits.bound h.points (fun x y => u.x*x+u.y*y)
    (fun v => u.x*v.x+u.y*v.y) u.x u.y 0
    (fun _ _ => (add_zero _).symm) (fun v => by push_cast; exact le_rfl)
  unfold value maxAt
  push_cast
  refine add_le_add c ?_
  rcases le_total (0:ℝ) u.t with ht|ht
  · exact (mul_le_mul_of_nonneg_left h.bounds.T ht).trans (le_max_right _ _)
  exact (mul_le_mul_of_nonpos_left h.bounds.t ht).trans (le_max_left _ _)

structure Row where
  c : ℤ
  w : Index → Weight

def Row.zero : Row := ⟨0,fun _ => Weight.zero⟩
def Row.plus (u v : Row) : Row := ⟨u.c+v.c,fun i => (u.w i).plus (v.w i)⟩
def Row.times (u : Row) (k : ℤ) : Row := ⟨k*u.c,fun i => (u.w i).times k⟩
def Row.item (i : Index) (u : Weight) (c : ℤ := 0) : Row :=
  ⟨c, fun j => if j=i then u else Weight.zero⟩
def Row.pair (i j : Index) (u v : Weight) (c : ℤ := 0) :=
  (item i u c).plus (item j v)
def Row.value (r : Row) (F : Sites) : ℝ :=
  r.c + ∑ i : Index, (r.w i).value (F i) (origin F)
def Row.Holds (r : Row) (F : Sites) := 0 ≤ r.value F

def total (f : Index → ℤ) :=
  ((f 0+f 1)+(f 2+f 3))+((f 4+f 5)+(f 6+f 7))
def Row.maxAt (r : Row) (P : Atlas) := r.c + total (fun i => (r.w i).maxAt (P i))
def Covered (P : Atlas) (F : Sites) := ∀ i, (P i).Covers (F i) (origin F)
def Located (A : Domain) (F : Sites) := ∀ i, (A i).Contains (F i) (origin F)

theorem total_sum (f : Index → ℤ) : total f = ∑ i, f i := by
  unfold total
  simp only [Index,Fin.sum_univ_succ]
  change _ = f 0+(f 1+(f 2+(f 3+(f 4+(f 5+(f 6+(f 7+0)))))))
  ring

variable {F : Sites} {P : Atlas} {a b : Row}

theorem Row.upper (r : Row) (h : Covered P F) : r.value F ≤ r.maxAt P := by
  rw [value,maxAt,total_sum]
  push_cast
  exact add_le_add (le_refl _) (Finset.sum_le_sum fun i _ => Weight.upper _ (h i))

@[simp] theorem Row.zero_value (F : Sites) : zero.value F = 0 := by simp [zero,value]

theorem Row.plus_value (a b : Row) (F : Sites) :
    (a.plus b).value F = a.value F+b.value F := by
  simp only [plus,value,Weight.value_plus,Finset.sum_add_distrib]
  push_cast
  ring

theorem Row.times_value (a : Row) (k : ℤ) (F : Sites) :
    (a.times k).value F = k*a.value F := by
  simp only [times,value,Weight.value_times,←Finset.mul_sum]
  push_cast
  ring

theorem Row.item_value (i : Index) (u : Weight) (c : ℤ) (F : Sites) :
    (Row.item i u c).value F = c + u.value (F i) (origin F) := by
  simp only [item,value]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp only [ite_eq_right hji,Weight.value_zero]
  · simp

theorem Row.pair_value (i j : Index) (u v : Weight) (c : ℤ) (F : Sites) :
    (Row.pair i j u v c).value F =
      c + u.value (F i) (origin F) + v.value (F j) (origin F) := by
  simp only [pair,plus_value,item_value,Int.cast_zero,zero_add]

theorem Row.Holds.plus (ha : a.Holds F) (hb : b.Holds F) : (a.plus b).Holds F := by
  unfold Holds
  rw [plus_value]
  exact add_nonneg ha hb

theorem Row.Holds.times (ha : a.Holds F) {k : ℤ} (h : 0 ≤ k) : (a.times k).Holds F := by
  unfold Holds
  rw [times_value]
  exact mul_nonneg (Int.cast_nonneg h) ha

theorem Row.Holds.reduce (h : Covered P F) (ha : a.Holds F) {k : ℕ}
    (hk : 0 < k) (hc : (a.plus (b.times (-(k:ℤ)))).maxAt P ≤ 0) : b.Holds F := by
  have u := (Row.upper _ h).trans (Int.cast_nonpos.mpr hc)
  rw [Row.plus_value,Row.times_value,Int.cast_neg] at u
  unfold Holds at ha ⊢
  apply nonneg_of_mul_nonneg_right _ (Int.cast_pos.mpr (show (0:ℤ)<(k:ℤ) by omega) : (0:ℝ)<(k:ℤ))
  linarith only [ha,u]

end
end ElevenPilot.Clearing
