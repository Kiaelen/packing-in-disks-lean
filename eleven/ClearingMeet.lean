module
public import ClearingCross
@[expose] public section

/-! ## Center order and the range of possible separating directions -/
namespace ElevenPilot.Clearing.Ring
open Real Twelve Short Twelve.Three ElevenOuter
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192

def down (x : ℤ) :=
  x*10000000000 / (if x < 0 then 5454153912482 else 5454153912483)

theorem down_ok {x : ℤ} {v : ℝ} (e : x ≤ 1000000*v) : degrees (down x) ≤ v := by
  have m : -unit16 (-(down x)) ≤ x*10000000000 := by
    unfold unit16 down
    split_ifs <;> omega
  have a := Int.cast_le (R:=ℝ) |>.mpr m
  push_cast at a
  have b := unit16_le (-(down x))
  rw [degrees_neg] at b
  linarith only [a,b,e]

def radial (b : Bin) (neg : Bool) (k : ℤ) : Bool :=
  let h := if neg then vert b else (vert b).inv
  decide (0 < b.x ∧ -2880 < k ∧ k < 2880 ∧ gross h (horiz b) k ≤ 0)

variable {q p : Square} {u : ℝ} {a b : Bin}

theorem radial_ok (h : b.Contains p u) {k : ℤ} {r : Bool}
    (ok : radial b r k=true) : degrees k ≤ beta p.a (sign r*p.b) := by
  simp only [radial,decide_eq_true_eq] at ok
  obtain ⟨x,l,m,e⟩ := ok
  have g : (if r then vert b else (vert b).inv).contains (-(sign r:ℝ)*localY p) := by
    have b₀ : (vert b).contains (localY p) := ⟨h.y,h.Y⟩
    cases r
    · simpa [sign] using b₀.inv
    simpa [sign] using b₀
  have a₀ : (horiz b).contains (localX p) := ⟨h.x,h.X⟩
  have w := (gross_ok g a₀ (by omega : -5760 ≤ k) (by omega)).trans
    (Int.cast_nonpos (R:=ℝ) |>.mpr e)
  have ht : |degrees k| < π/2 := by
    have a' := degrees_mono (show k ≤ 2879 by omega)
    have b' := degrees_mono (show -2879 ≤ k by omega)
    rw [abs_lt]
    unfold degrees Three.unit at a' b' ⊢
    push_cast at a' b'
    exact ⟨by linarith only [b',pi_pos],by linarith only [a',pi_pos]⟩
  have xp := (Int.cast_pos (R:=ℝ) |>.mpr x).trans_le h.x
  unfold localX at xp
  unfold wave localX localY at w
  have hs : tan (degrees k) ≤ sign r*p.b/p.a := by
    rw [tan_eq_sin_div_cos,div_le_div_iff₀ (cos_pos_of_mem_Ioo (abs_lt.mp ht))
      (show 0<p.a by linarith only [xp])]
    linarith only [w]
  have g' := arctan_mono hs
  rw [arctan_tan (abs_lt.mp ht).1 (abs_lt.mp ht).2] at g'
  exact g'

def base (a b : Bin) (j k : ℤ) : ℤ :=
  let l := down (b.t-a.T)
  if j=0 ∧ k=0 then l
  else if radial a false j && radial b true k then max l (j+k) else l

theorem base_ok (ha : a.Contains q u) (hb : b.Contains p u)
    (h : Link q p 0) (j k : ℤ) : degrees (base a b j k) ≤ p.θ-q.θ := by
  have t := ha.T
  have s := hb.t
  unfold rot at t s
  have l : degrees (down (b.t-a.T)) ≤ p.θ-q.θ := down_ok
    (by push_cast; linarith only [t,s])
  unfold base
  dsimp only
  split
  · exact l
  split
  · rename_i g
    rw [Bool.and_eq_true] at g
    have f := radial_ok ha g.1
    have v := radial_ok hb g.2
    simp [sign] at f
    simp [sign,beta_neg] at v
    have m := h.ordered
    norm_num [direction,Pressure.tick] at m
    rcases le_total (down (b.t-a.T)) (j+k) with e | e
    · rw [max_eq_right e,degrees_add]
      linarith only [f,v,m]
    rwa [max_eq_left e]
  exact l

def collides (a b : Bin) (j k : ℤ) : Bool :=
  let l := base a b j k
  let r := -down (a.t-b.T)
  decide (r<l) || spanTest a b r 6 l

theorem collides_ok (ha : a.Contains q u) (hb : b.Contains p u)
    (h : Link q p 0) {j k : ℤ} (ok : collides a b j k=true) : False := by
  have l := base_ok ha hb h j k
  have t := ha.t
  have s := hb.T
  unfold rot at t s
  have m : degrees (down (a.t-b.T)) ≤ q.θ-p.θ := down_ok
    (by push_cast;linarith only [t,s])
  have r : p.θ-q.θ ≤ degrees (-down (a.t-b.T)) := by
    rw [degrees_neg]
    linarith only [m]
  simp only [collides,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with ok|ok
  · exact spanTest_ok (n:=0) ha hb h.sep l r (by rw [spanTest,decide_eq_true_eq];exact ok)
  exact spanTest_ok ha hb h.sep l r ok

end
end ElevenPilot.Clearing.Ring
