module
public import ElevenAssembly
public import ElevenTransport

@[expose] public section

/-!
# Eleven independent side lengths in a unit disk

In the same pointwise model as SquareGrid, the common size can be replaced
by eleven positive lengths. Uniform scaling preserves admissibility, and
every admissible choice can be shrunk to the minimum of its lengths.
-/
namespace ElevenRoot
open SquareGrid Quadratic
noncomputable section
set_option maxHeartbeats 1200000

def Varied (f : Fin 11 → Pose) (d : Fin 11 → ℝ) (r : ℝ) : Prop :=
  0 ≤ r ∧ (∀ i, 0 < d i) ∧ (∀ i, valid (f i)) ∧
  (∀ i z, closed (f i) (d i) z → z.1^2 + z.2^2 ≤ r^2) ∧
  ∀ i j, i ≠ j → ∀ z, inside (f i) (d i) z → ¬inside (f j) (d j) z

def dilate (a : ℝ) (p : Pose) : Pose := ⟨p.u,p.v,a*p.a,a*p.b⟩

variable {a r : ℝ} {f : Fin 11 → Pose} {d : Fin 11 → ℝ}

private theorem scale_coords (ha : 0 < a) (p : Pose) (z : Point) :
    |X (dilate a p) (a*z.1,a*z.2) - (dilate a p).a| = a * |X p z - p.a| ∧
    |Y (dilate a p) (a*z.1,a*z.2) - (dilate a p).b| = a * |Y p z - p.b| := by
  have h (v : ℝ) : a * |v| = |a*v| := by rw [abs_mul,abs_of_pos ha]
  simp only [dilate,X,Y]
  constructor <;> rw [h] <;> congr 1 <;> ring

theorem Varied.scale (P : Varied f d r) (ha : 0 < a) :
    Varied (dilate a ∘ f) (fun i => a*d i) (a*r) := by
  have onto (z : Point) : ∃ w : Point, (a*w.1,a*w.2) = z := by
    exact ⟨(z.1/a,z.2/a),by simp only [mul_div_cancel₀ _ ha.ne']⟩
  have eq (i : Fin 11) : a*d i/2 = a*(d i/2) := by ring
  have hin (i : Fin 11) (z : Point) :
      inside ((dilate a ∘ f) i) (a*d i) (a*z.1,a*z.2) ↔ inside (f i) (d i) z := by
    rw [Function.comp_apply,inside,(scale_coords ha _ _).1,(scale_coords ha _ _).2,
      eq,mul_lt_mul_iff_right₀ ha,mul_lt_mul_iff_right₀ ha,inside]
  refine ⟨mul_nonneg ha.le P.1,fun i => mul_pos ha (P.2.1 i),P.2.2.1,?_,?_⟩
  · intro i z
    obtain ⟨w,rfl⟩ := onto z
    intro hz
    rw [Function.comp_apply,closed,(scale_coords ha _ _).1,(scale_coords ha _ _).2,
      eq,mul_le_mul_iff_right₀ ha,mul_le_mul_iff_right₀ ha] at hz
    simpa only [mul_pow,mul_add] using
      mul_le_mul_of_nonneg_left (P.2.2.2.1 i w hz) (sq_nonneg a)
  · intro i j hij z
    obtain ⟨w,rfl⟩ := onto z
    exact fun hi hj => P.2.2.2.2 i j hij w ((hin _ _).mp hi) ((hin _ _).mp hj)

theorem Varied.shrink (P : Varied f d r) (hd : ∀ i, 1 ≤ d i) : Packing f 1 r := by
  have half (i) : 1/2 ≤ d i/2 := by linarith only [hd i]
  refine ⟨P.1,P.2.2.1,fun i z hz => P.2.2.2.1 i z
    ⟨hz.1.trans (half i),hz.2.trans (half i)⟩,?_⟩
  exact fun i j hij z hi hj => P.2.2.2.2 i j hij z
    ⟨hi.1.trans_le (half i),hi.2.trans_le (half i)⟩
    ⟨hj.1.trans_le (half j),hj.2.trans_le (half j)⟩

theorem varied_down (P : Packing f 1 r) (hr : 0 < r) :
    Varied (dilate (1/r) ∘ f) (fun _ => 1/r) 1 := by
  have h : Varied f (fun _ => 1) r :=
    ⟨P.1,fun _ => one_pos,P.2.1,P.2.2.1,P.2.2.2⟩
  simpa only [mul_one,one_div,inv_mul_cancel₀ hr.ne'] using h.scale (one_div_pos.mpr hr)

/-- Scaling by the radius and then back leaves every original pose unchanged. -/
theorem varied_restore (P : Packing (dilate r ∘ f) 1 r) (hr : 0 < r) :
    Varied f (fun _ => 1/r) 1 := by
  have he : dilate (1/r) ∘ (dilate r ∘ f) = f := by
    funext i
    simp only [Function.comp_apply,dilate,one_div,inv_mul_cancel_left₀ hr.ne']
  simpa only [he] using varied_down P hr

/-- The optimal common lower bound on the eleven lengths is attained. -/
theorem varied_capacity {t : Vec 26} (he : Enclosed t)
    (Hmin : IsLeast {r : ℝ | UnitFeasible 11 r} (t 25)) :
    IsGreatest {s : ℝ | ∃ f d, Varied f d 1 ∧ s = ⨅ i, d i} (1/t 25) := by
  have ht : 0 < t 25 := by linarith only [(radius_bounds he).1]
  obtain ⟨f,hf⟩ := Hmin.1
  refine ⟨⟨_,_,varied_down hf ht,(ciInf_const).symm⟩,?_⟩
  rintro s ⟨g,e,P,rfl⟩
  by_contra! h
  have hs := (one_div_pos.mpr ht).trans h
  have hd (i : Fin 11) : 1 ≤ 1/(⨅ j, e j) * e i := by
    rw [one_div,le_inv_mul_iff₀ hs,mul_one]
    exact ciInf_le (Set.finite_range e).bddBelow i
  have hle := Hmin.2 ⟨_, (P.scale (one_div_pos.mpr hs)).shrink hd⟩
  rw [mul_one] at hle
  have hlt := (div_lt_iff₀ ht).mp h
  linarith only [hlt,(le_div_iff₀ hs).mp hle]

end
end ElevenRoot
