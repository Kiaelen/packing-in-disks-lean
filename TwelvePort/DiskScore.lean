module

public import TwelvePort.Theorem

@[expose] public section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/-! The variable-side, fixed-radius normalization. A submitted square is
specified by its center and one half-edge u. The other half-edge is
(-u.2,u.1). We allow unequal scales and maximize their minimum. -/
namespace Twelve.DiskScore
noncomputable section
open Real

def grow (s : ℝ) (z : Point) : Point := (s*z.1,s*z.2)
def vec (r θ : ℝ) : Point := (r*cos θ,r*sin θ)

def hit (c u z : Point) : Prop :=
  |(z.1-c.1)*u.1 + (z.2-c.2)*u.2| ≤ norm2 u ∧
  |(z.2-c.2)*u.1 - (z.1-c.1)*u.2| ≤ norm2 u

def inside (c u z : Point) : Prop :=
  |(z.1-c.1)*u.1 + (z.2-c.2)*u.2| < norm2 u ∧
  |(z.2-c.2)*u.1 - (z.1-c.1)*u.2| < norm2 u

def Layout (d : Point) (s : ℝ) (c u : Fin 12 → Point) : Prop :=
  0 < s ∧ (∀ i, s^2 ≤ 4*norm2 (u i)) ∧
  (∀ i z, hit (c i) (u i) z → norm2 (z-d) ≤ 1) ∧
  (∀ i j, i ≠ j → ∀ z, inside (c i) (u i) z → ¬ inside (c j) (u j) z)

lemma norm_vec (r θ : ℝ) : norm2 (vec r θ) = r^2 := by
  simp only [norm2,vec]
  linear_combination r^2*sin_sq_add_cos_sq θ

lemma decompose {s : ℝ} (hs : 0 < s) (u : Point) (hu : s^2 ≤ 4*norm2 u) :
    ∃ r θ : ℝ, s/2 ≤ r ∧ u = vec r θ := by
  let r := √(norm2 u)
  have hu' : 0 < norm2 u := by nlinarith
  have hr : 0 < r := sqrt_pos.mpr hu'
  have hr2 : r^2 = norm2 u := sq_sqrt hu'.le
  have hg : (u.1/r)^2 + (u.2/r)^2 = 1 := by
    rw [div_pow,div_pow,←add_div]
    exact (div_eq_iff (pow_ne_zero 2 hr.ne')).mpr (by rw [one_mul,hr2];rfl)
  have ⟨hl,hh⟩ := abs_le_of_sq_le_sq' (a := u.1/r) (b := 1)
    (by nlinarith [sq_nonneg (u.2/r)]) (by norm_num)
  have hcos := cos_arccos hl hh
  have hsin : sin (arccos (u.1/r)) = |u.2/r| := by
    rw [sin_arccos,show 1-(u.1/r)^2=(u.2/r)^2 by linarith,Real.sqrt_sq_eq_abs]
  have hb : s/2 ≤ r := by nlinarith
  rcases le_total 0 (u.2/r) with ha|ha
  · refine ⟨r, arccos (u.1/r),hb,?_⟩
    rw [vec,hcos,hsin,abs_of_nonneg ha,mul_div_cancel₀ _ hr.ne',mul_div_cancel₀ _ hr.ne']
  · refine ⟨r, -arccos (u.1/r),hb,?_⟩
    rw [vec,cos_neg,sin_neg,hcos,hsin,abs_of_nonpos ha,neg_neg,
      mul_div_cancel₀ _ hr.ne',mul_div_cancel₀ _ hr.ne']

lemma grow_inv {s : ℝ} (hs : 0 < s) (z : Point) :
    grow s (grow (1/s) z) = z := by
  apply Prod.ext <;> simp only [grow] <;> field_simp

lemma norm_grow (s : ℝ) (z d : Point) :
    norm2 (grow s z-grow s d) = s^2 * norm2 (z-d) := by
  simp only [norm2,grow,Prod.fst_sub,Prod.snd_sub]
  ring

lemma scale_hit {s r θ : ℝ} (hs : 0 < s) (hr : 0 < r) (z c : Point) :
    hit (grow s c) (vec r θ) (grow s z) ↔
    s*|(frame θ (z-c)).1| ≤ r ∧ s*|(frame θ (z-c)).2| ≤ r := by
  rw [hit,norm_vec]
  simp only [frame,vec,grow,Prod.fst_sub,Prod.snd_sub]
  rw [show (s*z.1-s*c.1)*(r*cos θ)+(s*z.2-s*c.2)*(r*sin θ) =
      r*(s*((z.1-c.1)*cos θ+(z.2-c.2)*sin θ)) by ring,
      show (s*z.2-s*c.2)*(r*cos θ)-(s*z.1-s*c.1)*(r*sin θ) =
      r*(s*((z.2-c.2)*cos θ-(z.1-c.1)*sin θ)) by ring]
  simp only [abs_mul,abs_of_pos hs,abs_of_pos hr,pow_two,mul_le_mul_iff_right₀ hr]

lemma scale_inside {s r θ : ℝ} (hs : 0 < s) (hr : 0 < r) (z c : Point) :
    inside (grow s c) (vec r θ) (grow s z) ↔
    s*|(frame θ (z-c)).1| < r ∧ s*|(frame θ (z-c)).2| < r := by
  rw [inside,norm_vec]
  simp only [frame,vec,grow,Prod.fst_sub,Prod.snd_sub]
  rw [show (s*z.1-s*c.1)*(r*cos θ)+(s*z.2-s*c.2)*(r*sin θ) =
      r*(s*((z.1-c.1)*cos θ+(z.2-c.2)*sin θ)) by ring,
      show (s*z.2-s*c.2)*(r*cos θ)-(s*z.1-s*c.1)*(r*sin θ) =
      r*(s*((z.2-c.2)*cos θ-(z.1-c.1)*sin θ)) by ring]
  simp only [abs_mul,abs_of_pos hs,abs_of_pos hr,pow_two,mul_lt_mul_iff_right₀ hr]

def slide (θ : ℝ) (e : ℝ) (c : Point) : Point := c + frame (-θ) (e,0)

lemma slide_coords (θ e : ℝ) (z c : Point) :
    frame θ (z-slide θ e c) = frame θ (z-c)-(e,0) := by
  rw [slide,←sub_sub,Rigid.frame_sub,frame_inv]

lemma inscribe {s : ℝ} {d : Point} {c u : Fin 12 → Point}
    (p : Layout d s c u) (r θ e : Fin 12 → ℝ)
    (hu : ∀ i, u i = vec (r i) (θ i))
    (margin : ∀ i, s*(1/2+|e i|) ≤ r i) :
    WorldPacking (grow (1/s) d)
      (fun i => slide (θ i) (e i) (grow (1/s) (c i))) θ (1/s) := by
  have hs := p.1
  have hr (i) : s/2 ≤ r i := by
    linarith only [margin i,mul_nonneg hs.le (abs_nonneg (e i))]
  have hpos (i) : 0 < r i := by linarith [hr i]
  let c' := fun i => grow (1/s) (c i)
  have hci (i) : c i = grow s (c' i) := (grow_inv hs (c i)).symm
  have shift (i : Fin 12) (z : Point) :
      |(frame (θ i) (z-c' i)).1| ≤
        |(frame (θ i) (z-c' i)).1-e i|+|e i| := by
    simpa only [sub_add_cancel] using
      abs_add_le ((frame (θ i) (z-c' i)).1-e i) (e i)
  have aux {i : Fin 12} {z : Point}
      (h : worldInside (slide (θ i) (e i) (c' i)) (θ i) z) :
      inside (c i) (u i) (grow s z) := by
    rw [hci,hu,scale_inside hs (hpos i)]
    simp only [worldInside,slide_coords,Prod.fst_sub,Prod.snd_sub,sub_zero] at h
    constructor
    · apply lt_of_lt_of_le _ (margin i)
      exact mul_lt_mul_of_pos_left (by linarith only [h.1,shift i z]) hs
    · linarith only [hr i,mul_lt_mul_of_pos_left h.2 hs]
  refine ⟨by positivity,?_,?_⟩
  · intro i z hz
    change worldClosed (slide (θ i) (e i) (c' i)) (θ i) z at hz
    simp only [worldClosed,slide_coords,Prod.fst_sub,Prod.snd_sub,sub_zero] at hz
    have hp : hit (c i) (u i) (grow s z) := by
      rw [hci,hu,scale_hit hs (hpos i)]
      constructor
      · apply le_trans _ (margin i)
        exact mul_le_mul_of_nonneg_left (by linarith only [hz.1,shift i z]) hs.le
      · linarith only [hr i,mul_le_mul_of_nonneg_left hz.2 hs.le]
    have hb := p.2.2.1 i _ hp
    rw [← grow_inv hs d,norm_grow] at hb
    rw [div_pow,one_pow,le_div_iff₀ (by positivity),mul_comm]
    exact hb
  · intro i j hij z hi hj
    exact p.2.2.2 i j hij _ (aux hi) (aux hj)

lemma convert_out {s : ℝ} {d : Point} {c u : Fin 12 → Point}
    (p : Layout d s c u) :
    ∃ a θ, WorldPacking (grow (1/s) d) a θ (1/s) := by
  choose r θ hr hu using fun i => decompose p.1 (u i) (p.2.1 i)
  refine ⟨_,θ,inscribe p r θ (fun _ => 0) hu (fun i => ?_)⟩
  simp only [abs_zero,add_zero]
  linarith [hr i]

lemma convert_in {s : ℝ} (hs : 0 < s) {d : Point} {c : Fin 12 → Point}
    {θ : Fin 12 → ℝ} (p : WorldPacking d c θ (1/s)) :
    Layout (grow s d) s (fun i => grow s (c i)) (fun i => vec (s/2) (θ i)) := by
  have hs2 : 0 < s/2 := by positivity
  refine ⟨hs,fun i => ?_,?_,?_⟩
  · rw [norm_vec]
    linarith
  · intro i z hz
    generalize he : grow (1/s) z = w
    have hw : z = grow s w := by rw [←he,grow_inv hs]
    rw [hw,scale_hit hs hs2] at hz
    have hmem : worldClosed (c i) (θ i) w := by
      constructor
      · exact (mul_le_mul_iff_right₀ hs).mp (by linarith only [hz.1])
      · exact (mul_le_mul_iff_right₀ hs).mp (by linarith only [hz.2])
    rw [hw,norm_grow]
    have ht := mul_le_mul_of_nonneg_left (p.2.1 i w hmem) (sq_nonneg s)
    exact ht.trans_eq (by field_simp)
  · intro i j hij z hi hj
    let w := grow (1/s) z
    have hw : z = grow s w := (grow_inv hs z).symm
    rw [hw,scale_inside hs hs2] at hi hj
    apply p.2.2 i j hij w
    · constructor
      · exact (mul_lt_mul_iff_right₀ hs).mp (by linarith only [hi.1])
      · exact (mul_lt_mul_iff_right₀ hs).mp (by linarith only [hi.2])
    · constructor
      · exact (mul_lt_mul_iff_right₀ hs).mp (by linarith only [hj.1])
      · exact (mul_lt_mul_iff_right₀ hs).mp (by linarith only [hj.2])

/-- For twelve possibly unequal squares in a unit disk, the largest lower
bound on their side lengths is √5/5. All components are arbitrary reals. -/
theorem greatest_score (d : Point) :
    IsGreatest {s : ℝ | ∃ c u, Layout d s c u} (√5 / 5) := by
  have hr : 0 < √5 := by positivity
  have hv : √5/5 = 1/√5 := by
    apply (eq_div_iff hr.ne').mpr
    linarith [sq_sqrt (show 0 ≤ (5:ℝ) by norm_num)]
  rw [hv]
  constructor
  · obtain ⟨c,θ,h⟩ := world_upper (grow √5 d)
    have h' : WorldPacking (grow √5 d) c θ (1/(1/√5)) := by simpa using h
    have he := convert_in (by positivity) h'
    rw [show grow (1/√5) (grow √5 d) = d by
      apply Prod.ext <;> simp only [grow] <;> field_simp] at he
    exact ⟨_,_,he⟩
  · rintro s ⟨c,u,p⟩
    have he := (least_radius _).2 (convert_out p)
    rw [le_div_iff₀ p.1] at he
    exact (le_div_iff₀ hr).mpr (by rw [mul_comm];exact he)

private lemma optimal_offset {d : Point} {c : Fin 12 → Point} {θ : Fin 12 → ℝ}
    (h : WorldPacking d c θ (√5)) (i : Fin 12) :
    |(frame (θ i) (c i-d)).1| = 1/2 ∨ |(frame (θ i) (c i-d)).1| = 3/2 := by
  have hp := (world_packing_iff.mp h).2
  rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 5)] at hp
  have hh := (classified verifiedBounds hp).2 i
  by_cases hi : (relativeSquare d (c i) (θ i)).inner
  · exact Or.inl (hh.1 hi).1
  · rcases hh.2 hi with ht|ht
    · exact Or.inr ht.1
    · exact Or.inl ht.2

private lemma gap_zero {x t : ℝ} (hx : |x| = 1/2 ∨ |x| = 3/2)
    (hy : |x+t| = 1/2 ∨ |x+t| = 3/2) (ht : 0 ≤ t) (hu : t ≤ 1/4) :
    t = 0 := by
  rcases le_total 0 x with h|h <;> rcases le_total 0 (x+t) with k|k <;>
    simp only [abs_of_nonneg,abs_of_nonpos,h,k] at hx hy <;>
    rcases hx with hx|hx <;> rcases hy with hy|hy <;> linarith

/-- Even if unequal side lengths are permitted, an optimal layout has no
larger tile. The squared side of every tile is exactly one fifth. -/
theorem equal_at_optimum {d : Point} {c u : Fin 12 → Point}
    (p : Layout d (√5/5) c u) (i : Fin 12) : 4*norm2 (u i) = 1/5 := by
  let s : ℝ := √5/5
  have hs : 0 < s := p.1
  have inv : 1/s = √5 := by
    apply (div_eq_iff hs.ne').mpr
    unfold s
    linarith [sq_sqrt (show 0 ≤ (5:ℝ) by norm_num)]
  choose r θ hr hu using fun j => decompose hs (u j) (p.2.1 j)
  let e := fun j => min (1/4) (r j/s-1/2)
  have he (j) : 0 ≤ e j := by
    apply le_min (by norm_num)
    apply sub_nonneg.mpr
    rw [le_div_iff₀ hs]
    linarith [hr j]
  have hx (w : Fin 12 → ℝ) (m : ∀ j, s*(1/2 + |w j|) ≤ r j) :
      |(frame (θ i) (grow (1/s) (c i)-grow (1/s) d)).1 + w i| = 1/2 ∨
      |(frame (θ i) (grow (1/s) (c i)-grow (1/s) d)).1 + w i| = 3/2 := by
    have hp := inscribe p r θ w hu m
    have hpr : WorldPacking (grow (1/s) d)
        (fun j => slide (θ j) (w j) (grow (1/s) (c j))) θ (√5) := by
      exact inv ▸ (show WorldPacking (grow (1/s) d)
        (fun j => slide (θ j) (w j) (grow (1/s) (c j))) θ (1/s) from hp)
    have hv (v z : Point) :
        frame (θ i) (slide (θ i) (w i) v - z) =
        frame (θ i) (v-z) + (w i,0) := by
      rw [add_comm (frame _ _),← sub_eq_iff_eq_add,← Rigid.frame_sub,
        sub_sub_sub_cancel_right,slide,add_sub_cancel_left,frame_inv]
    simpa only [hv,Prod.fst_add] using optimal_offset hpr i
  have hzero := hx (fun _ => 0) (by
    intro j
    simp only [abs_zero,add_zero]
    linarith [hr j])
  simp only [add_zero] at hzero
  have hslide := hx e (by
    intro j
    rw [abs_of_nonneg (he j),mul_comm,← le_div_iff₀ hs]
    linarith only [show e j ≤ r j/s-1/2 from min_le_right _ _])
  have hz := gap_zero hzero hslide (he i) (min_le_left _ _)
  have hri : r i=s/2 := by
    have hl := hr i
    rcases le_total (1/4) (r i/s-1/2) with ht|ht
    · unfold e at hz
      rw [min_eq_left ht] at hz
      norm_num at hz
    · unfold e at hz
      rw [min_eq_right ht] at hz
      have heq : r i/s=1/2 := by linarith
      rw [div_eq_iff hs.ne'] at heq
      linarith
  rw [hu,norm_vec,hri]
  unfold s
  linarith [sq_sqrt (show 0 ≤ (5:ℝ) by norm_num)]

/-- An optimal layout is the reference cross after centering the disk,
dilating by √5, and applying one common rotation and one relabelling.
The equivalence holds for the closed tiles and for their interiors. -/
theorem unique_at_optimum {d : Point} {c u : Fin 12 → Point}
    (p : Layout d (√5/5) c u) :
    ∃ t : ℝ, ∃ σ : Equiv.Perm (Fin 12), ∀ i z,
      (hit (c i) (u i) z ↔
        (cross (σ i)).closed (frame t (grow √5 (z-d)))) ∧
      (inside (c i) (u i) z ↔
        (cross (σ i)).inside (frame t (grow √5 (z-d)))) := by
  let s : ℝ := √5/5
  have hs : 0 < s := p.1
  have inv : 1/s = √5 := by
    apply (div_eq_iff hs.ne').mpr
    unfold s
    linarith [sq_sqrt (show 0 ≤ (5:ℝ) by norm_num)]
  have hs2 : s^2 = 1/5 := by
    unfold s
    rw [div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    norm_num
  choose r θ hr hu using fun i => decompose hs (u i) (p.2.1 i)
  have hv (i) : u i = vec (s/2) (θ i) := by
    have he := equal_at_optimum p i
    rw [hu,norm_vec] at he
    have hri : r i = s/2 := by nlinarith [hr i]
    rw [hu,hri]
  have hz (a : ℝ) (x : Point) : slide a 0 x = x := by
    have h : frame (-a) (0,0) = (0 : Point) := by ext <;> simp [frame]
    rw [slide,h,add_zero]
  have hp := inscribe p (fun _ => s/2) θ (fun _ => 0) hv (by
    intro i
    change s * (1/2 + |(0:ℝ)|) ≤ s/2
    rw [abs_zero,add_zero]
    exact le_of_eq (by ring))
  change WorldPacking (grow (1/s) d)
    (fun i => slide (θ i) 0 (grow (1/s) (c i))) θ (1/s) at hp
  simp only [inv,hz] at hp
  obtain ⟨t,σ,h⟩ := Twelve.unique_packing hp
  refine ⟨t,σ,?_⟩
  intro i z
  have hc (w : Point) : grow s (grow √5 w) = w := inv ▸ grow_inv hs w
  have hd : grow √5 z - grow √5 d = grow √5 (z-d) := by
    apply Prod.ext <;> simp only [grow,Prod.fst_sub,Prod.snd_sub] <;> ring
  have hh := scale_hit (θ := θ i) hs (show 0 < s/2 by positivity)
    (grow √5 z) (grow √5 (c i))
  have hi := scale_inside (θ := θ i) hs (show 0 < s/2 by positivity)
    (grow √5 z) (grow √5 (c i))
  rw [hc,hc,← hv i] at hh hi
  simp only [show s/2 = s*(1/2) by ring, mul_le_mul_iff_right₀ hs,
    mul_lt_mul_iff_right₀ hs] at hh hi
  have hx := h i (grow √5 z)
  rw [hd] at hx
  exact ⟨hh.trans hx.1, hi.trans hx.2⟩

end
end Twelve.DiskScore
