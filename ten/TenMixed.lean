module

public import TenScale

@[expose] public section

/-!
# Equality for ten possibly unequal squares

Every site of the family, corners included, has a neighbour within
one unit in both coordinates. Any strict enlargement would create
an open overlap in both projections.
-/
namespace Twelve.TenClass
open Real Rigid TenMeasure
noncomputable section

theorem Parameters.contact (p : Parameters) (i : Fin 10) :
    ∃ j : Fin 10, i ≠ j ∧ |(p.sites i).1-(p.sites j).1| ≤ 1 ∧
      |(p.sites i).2-(p.sites j).2| ≤ 1 := by
  have hL := Ten.facts.2.1
  have ha := p.ha
  have ha' := p.ha'
  have hb := p.hb
  have hb' := p.hb'
  have ht := p.ht
  have htu := p.htu
  have huv := p.huv
  have hvw := p.hvw
  have hw := p.hw
  fin_cases i
  · refine ⟨1,by decide,?_⟩
    change |(-1:ℝ)-0| ≤ 1 ∧ |1-p.a| ≤ 1
    exact ⟨by norm_num,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  · refine ⟨0,by decide,?_⟩
    change |(0:ℝ)- -1| ≤ 1 ∧ |p.a-1| ≤ 1
    exact ⟨by norm_num,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  · refine ⟨1,by decide,?_⟩
    change |(1:ℝ)-0| ≤ 1 ∧ |1-p.a| ≤ 1
    exact ⟨by norm_num,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  · refine ⟨0,by decide,?_⟩
    change |p.t- -1| ≤ 1 ∧ |(0:ℝ)-1| ≤ 1
    exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,by norm_num⟩
  · refine ⟨0,by decide,?_⟩
    change |p.u- -1| ≤ 1 ∧ |(0:ℝ)-1| ≤ 1
    exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,by norm_num⟩
  · refine ⟨2,by decide,?_⟩
    change |p.v-1| ≤ 1 ∧ |(0:ℝ)-1| ≤ 1
    exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,by norm_num⟩
  · refine ⟨2,by decide,?_⟩
    change |p.w-1| ≤ 1 ∧ |(0:ℝ)-1| ≤ 1
    exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,by norm_num⟩
  · refine ⟨8,by decide,?_⟩
    change |(-1:ℝ)-0| ≤ 1 ∧ |-1- -p.b| ≤ 1
    exact ⟨by norm_num,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  · refine ⟨7,by decide,?_⟩
    change |(0:ℝ)- -1| ≤ 1 ∧ |-p.b- -1| ≤ 1
    exact ⟨by norm_num,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  · refine ⟨8,by decide,?_⟩
    change |(1:ℝ)-0| ≤ 1 ∧ |-1- -p.b| ≤ 1
    exact ⟨by norm_num,abs_le.mpr ⟨by linarith,by linarith⟩⟩

private theorem common (a b s t : ℝ) (he : |a-b| ≤ 1) (hs : optimum < s)
    (ht : optimum ≤ t) : ∃ z : ℝ, |z-optimum*a| < s/2 ∧ |z-optimum*b| < t/2 := by
  have hp := optimum_pos
  have h := mul_le_mul_of_nonneg_left he hp.le
  rw [show optimum * |a-b| = |optimum*(a-b)| by rw [abs_mul,abs_of_pos hp]] at h
  obtain ⟨u,v⟩ := abs_le.mp h
  have hh : max (optimum*a-s/2) (optimum*b-t/2) <
      min (optimum*a+s/2) (optimum*b+t/2) := by
    rw [max_lt_iff,lt_min_iff,lt_min_iff]
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  obtain ⟨x,hx,hx'⟩ := exists_between hh
  obtain ⟨hx₁,hx₂⟩ := max_lt_iff.mp hx
  obtain ⟨hx₃,hx₄⟩ := lt_min_iff.mp hx'
  exact ⟨x,abs_lt.mpr ⟨by linarith,by linarith⟩,abs_lt.mpr ⟨by linarith,by linarith⟩⟩

private theorem unturn (q : Square) (a : Point) (α s : ℝ)
    (h : center (turn α q) = uniformScale a ∧ aligned (turn α q))
    (x y : ℝ) (hx : |x-optimum*a.1| < s/2) (hy : |y-optimum*a.2| < s/2) :
    insideAt q s (frame (-α) (x,y)) := by
  have e : insideAt (turn α q) s (x,y) := by
    rw [insideAt,aligned_box h.2 _ (· < s/2),h.1]
    exact ⟨hx,hy⟩
  simp only [insideAt,turn,← frame_add,sub_eq_add_neg] at e ⊢
  exact e

variable {Q : Fin 10 → Square} {d : Fin 10 → ℝ}

/-- No side may be increased while all the others are at least the optimal size. -/
theorem UniformFamily.no_enlargement (H : UniformFamily Q) (P : Mixed Q d)
    (hd : ∀ i, optimum ≤ d i) : ∀ i, d i = optimum := by
  obtain ⟨α,p,σ,h⟩ := H
  intro i
  obtain ⟨i,rfl⟩ := σ.surjective i
  refine le_antisymm ?_ (hd _)
  by_contra! he
  obtain ⟨j,hij,hx,hy⟩ := p.contact i
  obtain ⟨x,hx,hx'⟩ := common _ _ _ _ hx he (hd (σ j))
  obtain ⟨y,hy,hy'⟩ := common _ _ _ _ hy he (hd (σ j))
  exact P.2.2 (σ i) (σ j) (σ.injective.ne hij) _
    (unturn _ _ _ _ (h i) x y hx hy) (unturn _ _ _ _ (h j) x y hx' hy')

theorem Mixed.saturated (h : ThreeExcluded) (P : Mixed Q d)
    (hd : optimum ≤ ⨅ i, d i) : (∀ i, d i = optimum) ∧ UniformFamily Q := by
  have hdi (i : Fin 10) : optimum ≤ d i :=
    hd.trans (ciInf_le (Set.finite_range d).bddBelow i)
  have hf := uniform_iff.mpr (classify_of_three h (mixed_scaled.mp (P.shrink hdi)))
  exact ⟨hf.no_enlargement P hdi,hf⟩

theorem mixed_upper (h : ThreeExcluded) (P : Mixed Q d) : (⨅ i, d i) ≤ optimum := by
  by_contra! hf
  have he := (P.saturated h hf.le).1
  rw [funext he,ciInf_const] at hf
  exact lt_irrefl _ hf

theorem mixed_rigidity (h : ThreeExcluded) :
    Mixed Q d ∧ (⨅ i, d i) = optimum ↔ (∀ i, d i = optimum) ∧ UniformFamily Q := by
  refine ⟨fun e => e.1.saturated h e.2.ge,?_⟩
  rintro ⟨he,hf⟩
  rw [funext he,ciInf_const]
  exact ⟨mixed_scaled.mpr (uniform_iff.mp hf).pack,rfl⟩

theorem mixed_attained : ∃ Q d, Mixed Q d ∧ optimum = ⨅ i, d i := by
  let Q : Fin 10 → Square := fun i => ⟨optimum*(tenExample i).a,
    optimum*(tenExample i).b,(tenExample i).θ⟩
  refine ⟨Q,fun _ => optimum,mixed_scaled.mpr ?_,by rw [ciInf_const]⟩
  have he : (fun i => normalized (Q i)) = tenExample := by
    funext i
    simp [Q, normalized,optimum_pos.ne']
  rw [he]
  exact ten_attained

theorem mixed_optimal (h : ThreeExcluded) :
    IsGreatest {t : ℝ | ∃ Q d, Mixed Q d ∧ t = ⨅ i, d i} optimum := by
  refine ⟨mixed_attained,?_⟩
  rintro t ⟨Q,d,P,rfl⟩
  exact mixed_upper h P

end
end Twelve.TenClass
