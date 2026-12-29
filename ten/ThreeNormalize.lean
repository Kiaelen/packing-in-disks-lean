module
public import TenMarker
public import TenReduction
public import ThreeCount

@[expose] public section

/-! ## Passing from geometric packings to three inner frames and seven markers -/
namespace Twelve.Three
open Real Rigid TenArc TenMeasure Finset
open scoped Classical
noncomputable section

def Small (q : Square) : Prop :=
  0 ≤ q.a ∧ q.a ≤ 80657/100000 ∧ 0 ≤ q.b ∧ q.b ≤ 80657/100000 ∧ q.a^2+q.b^2 < 1

def TripleTest : Prop :=
  ∀ q r s : Square, Small q → Small r → Small s →
    q.θ ≤ r.θ → r.θ ≤ s.θ → s.θ ≤ q.θ+2*π →
    (∀ p, q.inside p → ¬r.inside p) → (∀ p, r.inside p → ¬s.inside p) →
    (∀ p, s.inside p → ¬q.inside p) →
    ∀ T : Finset ℝ, T.card = 7 → Spaced T →
    (∀ t ∈ T, ∃ o : Square, o.far ≤ 9/2 ∧ Marks o t ∧
      (∀ p, q.inside p → ¬o.inside p) ∧ (∀ p, r.inside p → ¬o.inside p) ∧
      (∀ p, s.inside p → ¬o.inside p)) → False

theorem normalized (q : Square) (hn : Narrow q) :
    ∃ q' : Square, Small q' ∧ 0 ≤ q'.θ ∧ q'.θ ≤ 2*π ∧
      ∀ z, q'.inside z ↔ q.inside z := by
  obtain ⟨α,ha,hc⟩ := first_quadrant q
  obtain ⟨k,⟨hk,hk'⟩,_⟩ := existsUnique_sub_zsmul_mem_Ico (show 0 < 2*π by positivity) α 0
  rw [zero_add] at hk'
  refine ⟨⟨(center (turn α q)).1,(center (turn α q)).2,α-k • (2*π)⟩,?_,hk,hk'.le,?_⟩
  · obtain ⟨hd,hb⟩ := hn
    rw [max_lt_iff] at hb
    unfold TenMeasure.Inner at hd
    rcases hc with e|e <;> simp only [Small,e,sq_abs]
    · exact ⟨abs_nonneg _,hb.1.le,abs_nonneg _,hb.2.le,hd⟩
    · exact ⟨abs_nonneg _,hb.2.le,abs_nonneg _,hb.1.le,by rwa [add_comm]⟩
  · intro z
    rw [← turned_inside α q,aligned_inside ha]
    simp only [Square.inside,frame,zsmul_eq_mul,cos_sub_int_mul_two_pi,sin_sub_int_mul_two_pi]

private lemma choose_seven {Q : Fin 10 → Square} (P : Packing Q (9/2))
    (hc : (wideSet Q).card = 7) :
    ∃ T : Finset ℝ, T.card = 7 ∧ Spaced T ∧
      ∀ t ∈ T, ∃ i ∈ wideSet Q, Marks (Q i) t := by
  have e (i : ↥(wideSet Q)) := has_mark_non_narrow (Q i)
    ((containment _ _).mp (P.1 i)) ((mem_wideSet _).mp i.property)
  choose f hf using e
  have sep (i j : ↥(wideSet Q)) (h : i ≠ j) := P.2 i j (fun e => h (Subtype.ext e))
  have inj : Function.Injective f := by
    intro i j h
    by_contra hn
    have hm := mark_sep (sep i j hn) (hf i) (hf j)
    rw [h,sub_self,abs_zero] at hm
    linarith [pi_pos]
  refine ⟨(wideSet Q).attach.image f,by rw [card_image_of_injOn inj.injOn,card_attach,hc],?_,?_⟩
  · intro x hx y hy k hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact mark_sep (sep i j (fun e => hne (congrArg f e))) (hf i) (mark_shift (hf j) k)
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨i,i.property,hf i⟩

private lemma sort_three {α : Type} (f : α → ℝ) (a b c : α) (ha : a ≠ b)
    (hb : a ≠ c) (hc : b ≠ c) :
    ∃ i j k : α, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ f i ≤ f j ∧ f j ≤ f k := by
  rcases le_total (f a) (f b) with ab|ba
  · rcases le_total (f b) (f c) with bc|cb
    · exact ⟨a,b,c,ha,hc,hb.symm,ab,bc⟩
    rcases le_total (f a) (f c) with ac|ca
    · exact ⟨a,c,b,hb,hc.symm,ha.symm,ac,cb⟩
    · exact ⟨c,a,b,hb.symm,ha,hc,ca,ab⟩
  · rcases le_total (f a) (f c) with ac|ca
    · exact ⟨b,a,c,ha.symm,hb,hc.symm,ba,ac⟩
    rcases le_total (f b) (f c) with bc|cb
    · exact ⟨b,c,a,hc,hb.symm,ha,bc,ca⟩
    · exact ⟨c,b,a,hc.symm,ha.symm,hb,cb,ba⟩

theorem reduction (test : TripleTest) : ThreeExcluded := by
  intro Q P count _
  have hc : (wideSet Q).card = 7 := by have := narrow_wide Q; omega
  obtain ⟨T,ht,hsp,hh⟩ := choose_seven P hc
  let A := ↥(narrowSet Q)
  have hn (i : A) : Narrow (Q i) := (mem_filter.mp i.property).2
  choose g hs hg hu he using fun i : A => normalized (Q i) (hn i)
  have size : ((narrowSet Q).attach).card = 3 := by rw [card_attach,count]
  obtain ⟨a,b,c,ha,hb,hc',_⟩ := card_eq_three.mp size
  obtain ⟨i,j,k,hij,hjk,hki,hij',hjk'⟩ := sort_three (fun i : A => (g i).θ) a b c ha hb hc'
  have dis (i j : A) (hne : i ≠ j) (p : Point) (h : (g i).inside p) (h' : (g j).inside p) :=
    P.2 i j (fun e => hne (Subtype.ext e)) p ((he i p).mp h) ((he j p).mp h')
  refine test (g i) (g j) (g k) (hs i) (hs j) (hs k) hij' hjk'
    (by linarith [hg i,hu k]) (dis i j hij) (dis j k hjk) (dis k i hki) T ht hsp ?_
  intro t h
  obtain ⟨l,hl,hm⟩ := hh t h
  have d (i : A) (p : Point) (hp : (g i).inside p) : ¬(Q l).inside p := by
    have ne : (i : Fin 10) ≠ l := by
      intro ee
      exact (mem_filter.mp hl).2 (ee ▸ hn i)
    exact P.2 i l ne p ((he i p).mp hp)
  exact ⟨Q l,(containment _ _).mp (P.1 l),hm,d i,d j,d k⟩

end
end Twelve.Three
