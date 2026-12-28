module

public import ElevenData

@[expose] public section

/-!
The integer conditions from ElevenData imply genuine pointwise
containment and pairwise disjointness, including the boundaries here.
All angles are represented by unit real directions.
-/
namespace Eleven
noncomputable section
open SquareGrid

def realize (p : Datum) : Pose :=
  ⟨(p.u:ℝ)/p.d, (p.v:ℝ)/p.d, (p.a:ℝ)/D, (p.b:ℝ)/D⟩

def layout (i : Fin 11) : Pose := realize (table i)

private lemma Dpos : (0:ℝ) < D := by norm_num [D]

lemma real_valid {p : Datum} (h : Fits p) : valid (realize p) := by
  have hd : (0:ℝ) < p.d := by exact_mod_cast h.1
  have eq : (p.u:ℝ)^2+(p.v:ℝ)^2=(p.d:ℝ)^2 := by exact_mod_cast h.2.1
  simp only [valid,realize,div_pow,← add_div,eq]
  exact div_self (by positivity)

lemma real_contains {p : Datum} (h : Fits p) :
    ∀ z, closed (realize p) 1 z → z.1^2+z.2^2 ≤ ((B:ℝ)/D)^2 := by
  apply contains_all (real_valid h)
  have hd := Dpos
  have v : (2*|(p.a:ℝ)|+D)^2+(2*|(p.b:ℝ)|+D)^2 < (2*(B:ℝ))^2 := by
    exact_mod_cast h.2.2
  simp only [realize,abs_div,abs_of_pos hd]
  field_simp
  linarith only [v]

def proj (e : Axis) (z : Point) : ℝ := (e.1:ℝ)*z.1+(e.2:ℝ)*z.2

lemma projection_bounds {p : Datum} (h : Fits p) (e : Axis) (z : Point)
    (hz : closed (realize p) 1 z) :
    ((2*center p e-D*width p e:ℤ):ℝ) ≤ 2*(D:ℝ)*p.d*proj e z ∧
    2*(D:ℝ)*p.d*proj e z ≤ ((2*center p e+D*width p e:ℤ):ℝ) := by
  let x := X (realize p) z
  let y := Y (realize p) z
  let a : ℝ := ca p e
  let b : ℝ := cb p e
  have hd : (0:ℝ) < p.d := by exact_mod_cast h.1
  have hD := Dpos
  have ep : (p.d:ℝ)*proj e z = a*x+b*y := by
    calc
      _ = (p.d:ℝ)*proj e (world (realize p) x y) := by
          unfold x y
          rw [world_frame (real_valid h)]
      _ = a*x+b*y := by
          simp only [proj,world,realize,a,b,ca,cb]
          push_cast
          field_simp
          ring
  have cw : (width p e:ℝ) = |a|+|b| := by simp [a,b,width]
  have cc : (center p e:ℝ) = a*p.a+b*p.b := by simp [a,b,center]
  let err := a*(x-(realize p).a)+b*(y-(realize p).b)
  have he : |err| ≤ (width p e:ℝ)/2 := by
    rw [cw]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    have p1 : |x-(realize p).a| ≤ 1/2 := hz.1
    have p2 : |y-(realize p).b| ≤ 1/2 := hz.2
    linarith only [mul_le_mul_of_nonneg_left p1 (abs_nonneg a),
      mul_le_mul_of_nonneg_left p2 (abs_nonneg b)]
  have diff : 2*(D:ℝ)*p.d*proj e z - 2*(center p e:ℝ) = 2*(D:ℝ)*err := by
    rw [mul_assoc (2*(D:ℝ)) (p.d:ℝ), ep,cc]
    simp only [err,realize]
    field_simp
    ring
  obtain ⟨hl,hu⟩ := abs_le.mp he
  push_cast
  constructor <;> linarith only [diff,mul_le_mul_of_nonneg_left hl hD.le,
    mul_le_mul_of_nonneg_left hu hD.le]

lemma strict_separation {p q : Datum} {e : Axis}
    (hp : Fits p) (hq : Fits q) (hg : Gap p q e)
    (z : Point) (hz : closed (realize p) 1 z) (hw : closed (realize q) 1 z) :
    False := by
  have hpd : (0:ℝ) < p.d := by exact_mod_cast hp.1
  have hqd : (0:ℝ) < q.d := by exact_mod_cast hq.1
  have e' : ((2*center p e+D*width p e:ℤ):ℝ)*q.d <
      ((2*center q e-D*width q e:ℤ):ℝ)*p.d := by exact_mod_cast hg
  have x := mul_le_mul_of_nonneg_right (projection_bounds hp e z hz).2 hqd.le
  have y := mul_le_mul_of_nonneg_right (projection_bounds hq e z hw).1 hpd.le
  linarith only [e',x,y]

theorem closed_disjoint (i j : Fin 11) (hij : i ≠ j) (z : Point)
    (hi : closed (layout i) 1 z) (hj : closed (layout j) 1 z) : False := by
  rcases lt_or_gt_of_ne hij with h|h
  · obtain ⟨_,hg⟩ := all_separated _ _ h
    exact strict_separation (all_fit _) (all_fit _) hg z hi hj
  · obtain ⟨_,hg⟩ := all_separated _ _ h
    exact strict_separation (all_fit _) (all_fit _) hg z hj hi

theorem certified : Packing layout 1 (2.213866846133286448840043 : ℝ) := by
  have eq : (2.213866846133286448840043 : ℝ) = (B:ℝ)/D := by norm_num [B,D]
  rw [eq]
  refine ⟨by norm_num [B,D], fun i => real_valid (all_fit i),
    fun i => real_contains (all_fit i), ?_⟩
  intro i j hij z hi hj
  exact closed_disjoint i j hij z ⟨hi.1.le,hi.2.le⟩ ⟨hj.1.le,hj.2.le⟩

theorem witness : UnitFeasible 11 (2.213866846133286448840043 : ℝ) :=
  ⟨layout,certified⟩

theorem strict_upper : radius 11 < (2.213866846134 : ℝ) :=
  lt_of_le_of_lt (radius_le witness) (by norm_num)

end
end Eleven
