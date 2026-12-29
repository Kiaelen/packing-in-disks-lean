module
public import DiskGeometry

@[expose] public section
namespace Twelve.Three
open Real

noncomputable def lift (q : Square) : Square := ⟨q.a,q.b,q.θ+2*π⟩

theorem lift_inside (q : Square) (p : Point) : (lift q).inside p ↔ q.inside p := by
  simp only [lift, Square.inside,frame,cos_add_two_pi,sin_add_two_pi]

theorem sep_lift {q r : Square} (h : ∀ p, q.inside p → ¬r.inside p) :
    ∀ p, q.inside p → ¬(lift r).inside p :=
  fun p hp hr => h p hp ((lift_inside r p).mp hr)

def triad (u v w u' v' w' : ℤ) : Bool :=
  decide (360*32 < u+v+w ∨ 720*32 < u'+v'+w' ∨ 360*32 < u+u' ∨
    360*32 < v+v' ∨ 360*32 < w+w')

theorem triad_false {u v w u' v' w' : ℤ} {a b c unit : ℝ} (hunit : unit*5760=π)
    (hu : (u:ℝ)*unit ≤ b-a) (hv : (v:ℝ)*unit ≤ c-b) (hw : (w:ℝ)*unit ≤ a+2*π-c)
    (hu' : (u':ℝ)*unit ≤ a+2*π-b) (hv' : (v':ℝ)*unit ≤ b+2*π-c)
    (hw' : (w':ℝ)*unit ≤ c-a) (ht : triad u v w u' v' w' = true) : False := by
  have hp : 0 < unit := by linarith [pi_pos]
  simp only [triad,decide_eq_true_eq] at ht
  rcases ht with h|h|h|h|h <;>
    have hh := mul_lt_mul_of_pos_right ((Int.cast_lt (R := ℝ)).mpr h) hp <;>
    push_cast at hh <;> linarith

end Twelve.Three
