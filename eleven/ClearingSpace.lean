module
public import ClearingTrim

@[expose] public section

/-! ## Contraction by wall support and the ordered list of linear facets -/
namespace ElevenPilot.Clearing.Fast
open Real Twelve Short
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

/-- Trial square root by descending bits. The proposed result is checked
against the original squared radius before use. -/
def below (m : ℤ) : ℕ → ℤ → ℤ
  | 0, q => q
  | n+1, q =>
    let z := q + ((1:ℕ) <<< n : ℕ)
    below m n (if z*z < m then z else q)

def ceiling (x : ℤ) : ℤ :=
  let m := (221386685*221386685+9999)/10000-(x+500000)*(x+500000)
  max 0 (below m 22 0+1-500000)

def cap (x : ℤ) :=
  let y := ceiling x
  if 0≤y ∧ 221386685^2≤10000*((x+500000)^2+(y+500000)^2)
  then y else 3000000

private theorem cap_check (x : ℤ) :
    (0:ℝ) ≤ cap x ∧ (221386685:ℝ)^2 ≤
      10000*(((x:ℝ)+500000)^2+((cap x:ℝ)+500000)^2) := by
  unfold cap
  dsimp only
  split
  · rename_i h
    have t := Int.cast_le (R:=ℝ) |>.mpr h.2
    push_cast at t
    exact ⟨Int.cast_nonneg h.1,by linarith only [t]⟩
  · push_cast
    exact ⟨by norm_num,by linarith only [sq_nonneg ((x:ℝ)+500000)]⟩

private theorem wall_bound {p : ℤ} {x y : ℝ} (hp : 0≤p) (hx : p≤|x|)
    (hw : 10000*((|x|+500000)^2+(|y|+500000)^2) ≤ (221386685:ℝ)^2) :
    |y| ≤ cap p := by
  obtain ⟨l,r⟩ := cap_check p
  have g := pow_le_pow_left₀ (by linarith only [Int.cast_nonneg (R:=ℝ) hp])
    (show (p:ℝ)+500000 ≤ |x|+500000 by linarith only [hx]) 2
  have k : (|y|+500000)^2 ≤ ((cap p:ℝ)+500000)^2 := by linarith only [hw,r,g]
  linarith only [le_of_sq_le_sq k (by linarith only [l])]

def disk (b : Bin) : Bin :=
  let a := cap (max 0 b.x)
  let y := max b.y (-a)
  let Y := min b.Y a
  ⟨b.x,y,b.t,min b.X (cap (max (max 0 y) (-Y))),Y,b.T⟩

variable {N : ℤ} {V : List Ray} {q : Square} {t : ℝ} {b : Bin}

theorem disk_ok (g : Ground N V q) (h : b.Contains q t) :
    (disk b).Contains q t := by
  let a := cap (max 0 b.x)
  let y := max b.y (-a)
  let Y := min b.Y a
  have u : |localY q| ≤ a := wall_bound (p:=max 0 b.x) (le_max_left _ _)
    (by rw [Int.cast_max,Int.cast_zero]; exact max_le (abs_nonneg _) (h.x.trans (le_abs_self _)))
    g.wall
  have l : y ≤ localY q := by
    rw [show y=max b.y (-a) from rfl,Int.cast_max,Int.cast_neg]
    exact max_le h.y (abs_le.mp u).1
  have r : localY q ≤ Y := by
    rw [show Y=min b.Y a from rfl,Int.cast_min]
    exact le_min h.Y (abs_le.mp u).2
  have z : (max (max 0 y) (-Y) : ℤ) ≤ |localY q| := by
    rw [Int.cast_max,Int.cast_max,Int.cast_zero,Int.cast_neg]
    exact max_le (max_le (abs_nonneg _) (l.trans (le_abs_self _)))
      ((neg_le_neg r).trans (neg_le_abs _))
  have v : |localX q| ≤ cap (max (max 0 y) (-Y)) :=
    wall_bound ((le_max_left 0 y).trans (le_max_left _ _)) z (by rw [add_comm];exact g.wall)
  refine ⟨h.x,l,h.t,?_,r,h.T⟩
  change localX q ≤ (min b.X (cap (max (max 0 y) (-Y))) : ℤ)
  rw [Int.cast_min]
  exact le_min h.X ((le_abs_self _).trans v)

def floorAt (a l u : ℤ) := min (a*l) (a*u)

private theorem floorAt_ok (a : ℤ) {l u : ℤ} {x : ℝ} (hl : l≤x) (hu : x≤u) :
    (floorAt a l u : ℝ) ≤ a*x := by
  rw [floorAt,Int.cast_min,Int.cast_mul,Int.cast_mul]
  rcases le_total (0:ℝ) a with ha|ha
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hl ha)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hu ha)

def slice (b : Bin) (r : Ray) : Bin :=
  let k := floorAt r.y b.y b.Y
  let x := lower b.x (k-r.z) (-r.x)
  let X := upper b.X (r.z-k) r.x
  let j := floorAt r.x x X
  ⟨x,lower b.y (j-r.z) (-r.y),b.t,X,upper b.Y (r.z-j) r.y,b.T⟩

theorem slice_ok {r : Ray} (h : b.Contains q t)
    (p : r.holds (localX q) (localY q)) : (slice b r).Contains q t := by
  have k := floorAt_ok r.y h.y h.Y
  unfold Ray.holds at p
  have x : lower b.x (floorAt r.y b.y b.Y-r.z) (-r.x) ≤ localX q := by
    apply lower_ok h.x
    push_cast
    linarith only [p,k]
  have X : localX q ≤ upper b.X (r.z-floorAt r.y b.y b.Y) r.x := by
    apply upper_ok h.X
    push_cast
    linarith only [p,k]
  have j := floorAt_ok r.x x X
  simp only [slice]
  refine ⟨x,lower_ok h.y ?_,h.t,X,upper_ok h.Y ?_,h.T⟩
  · push_cast
    linarith only [p,j]
  · push_cast
    linarith only [p,j]

theorem facets_ok (h : b.Contains q t)
    (g : ∀ r∈V, r.holds (localX q) (localY q)) :
    (V.foldl slice b).Contains q t := by
  induction V generalizing b with
  | nil => exact h
  | cons r v ih =>
    exact ih (slice_ok h (g r (by simp))) (fun p a => g p (List.mem_cons_of_mem _ a))

end
end ElevenPilot.Clearing.Fast
