module
public import ThreeCount

@[expose] public section
/-! A common partition for all forbidden intervals enclosing the chosen phases.
This allows a single count mask to pass down an entire subdivision tree. -/
namespace Twelve.Three
open Finset Real
open scoped Classical
set_option maxHeartbeats 1800000

private lemma phase_lo {T : Finset ℝ} {A S L U x : ℝ} (hx : x ∈ T)
    (h : (L ≤ S ∧ S < U ∧ Free T A L U) ∨ (S ≤ L ∧ U ≤ S))
    (k : ℤ) (e : A+S < x+k*(2*π)) : A+U ≤ x+k*(2*π) := by
  rcases h with ⟨a,_,b⟩|⟨_,a⟩
  · exact (b x hx k).resolve_left (by linarith)
  · linarith

private lemma phase_hi {T : Finset ℝ} {A S L U x : ℝ} (hx : x ∈ T)
    (h : (L ≤ S ∧ S < U ∧ Free T A L U) ∨ (S ≤ L ∧ U ≤ S))
    (k : ℤ) (e : x+k*(2*π) ≤ A+S) : x+k*(2*π) ≤ A+L := by
  rcases h with ⟨_,a,b⟩|⟨a,_⟩
  · exact (b x hx k).resolve_right (by linarith)
  · linarith

theorem three_markers_all (A B C : ℝ)
    (hAB : A+π/9 < B) (hBC : B+π/9 < C) (hCA : C+π/9 < A+2*π)
    (S1 S2 S3 : ℝ)
    (h1 : 35*π/180 ≤ S1 ∧ S1 ≤ 55*π/180)
    (h2 : 35*π/180 ≤ S2 ∧ S2 ≤ 55*π/180)
    (h3 : 35*π/180 ≤ S3 ∧ S3 ≤ 55*π/180)
    (T : Finset ℝ) (hT : T.card = 7) (hd : Spaced T) :
    ∃ a b c : ℕ, a+b+c=7 ∧ ∀ L1 U1 L2 U2 L3 U3 : ℝ,
    ((L1 ≤ S1 ∧ S1 < U1 ∧ Free T A L1 U1) ∨ (S1 ≤ L1 ∧ U1 ≤ S1)) →
    ((L2 ≤ S2 ∧ S2 < U2 ∧ Free T B L2 U2) ∨ (S2 ≤ L2 ∧ U2 ≤ S2)) →
    ((L3 ≤ S3 ∧ S3 < U3 ∧ Free T C L3 U3) ∨ (S3 ≤ L3 ∧ U3 ≤ S3)) →
    Gap A B U1 L2 a ∧ Gap B C U2 L3 b ∧
      Gap C (A+2*π) U3 L1 c ∧ Gap B (A+2*π) U2 L1 (7-a) ∧
      Gap C (B+2*π) U3 L2 (7-b) ∧ Gap A C U1 L3 (7-c) := by
  have lift' (x : ℝ) : ∃ k : ℤ, A+S1 < x+k*(2*π) ∧ x+k*(2*π) ≤ A+S1+2*π := by
    obtain ⟨m,⟨lo,hi⟩,_⟩ :=
      existsUnique_sub_zsmul_mem_Ioc (show 0 < 2*π by positivity) x (A+S1)
    refine ⟨-m,?_⟩
    simp only [zsmul_eq_mul] at lo hi
    rw [Int.cast_neg,neg_mul,← sub_eq_add_neg]
    exact ⟨lo,hi⟩
  choose k hk using lift'
  let f (x : ℝ) := x+k x*(2*π)
  let S := T.filter (fun x => f x ≤ B+S2)
  let R := T.filter (fun x => f x ≤ C+S3)
  have sT : S ⊆ T := filter_subset _ _
  have rT : R ⊆ T := filter_subset _ _
  have sr : S ⊆ R := by
    intro x h
    obtain ⟨hx,hb⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hx,le_trans hb (show B+S2 ≤ C+S3 by linarith)⟩
  have sz := card_le_card sr
  have rz := card_le_card rT
  refine ⟨S.card,(R \ S).card,(T \ R).card,?_,?_⟩
  · rw [card_sdiff_of_subset sr,card_sdiff_of_subset rT]; omega
  intro L1 U1 L2 U2 L3 U3 e1 e2 e3
  have lo (x) (hx : x ∈ T) : A+U1 ≤ f x := phase_lo hx e1 (k x) (hk x).1
  have upper (x : ℝ) : x+↑(k x-1)*(2*π) = f x-2*π := by
    rw [Int.cast_sub,Int.cast_one,sub_mul,one_mul,← add_sub_assoc]
  have hi (x) (hx : x ∈ T) : f x ≤ A+2*π+L1 := by
    have aux := phase_hi hx e1 (k x - 1) (by rw [upper]; unfold f; linarith [(hk x).2])
    rw [upper] at aux; linarith
  have bLo (x) (hx : x ∈ T) (h : x ∉ S) : B+U2 ≤ f x :=
    phase_lo hx e2 (k x) (lt_of_not_ge (fun he => h (mem_filter.mpr ⟨hx,he⟩)))
  have cLo (x) (hx : x ∈ T) (h : x ∉ R) : C+U3 ≤ f x :=
    phase_lo hx e3 (k x) (lt_of_not_ge (fun he => h (mem_filter.mpr ⟨hx,he⟩)))
  have bHi (x) (hx : x ∈ S) : f x ≤ B+L2 :=
    phase_hi (sT hx) e2 (k x) (mem_filter.mp hx).2
  have cHi (x) (hx : x ∈ R) : f x ≤ C+L3 :=
    phase_hi (rT hx) e3 (k x) (mem_filter.mp hx).2
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply gap_from_lifts hd sT rfl
    exact fun x h => ⟨k x,lo x (sT h),bHi x h⟩
  · apply gap_from_lifts hd (sdiff_subset.trans rT) rfl
    intro x h
    obtain ⟨hr,hs⟩ := mem_sdiff.mp h
    exact ⟨k x,bLo x (rT hr) hs,cHi x hr⟩
  · apply gap_from_lifts hd sdiff_subset rfl
    intro x h
    obtain ⟨ht,hr⟩ := mem_sdiff.mp h
    exact ⟨k x,cLo x ht hr,hi x ht⟩
  · apply gap_from_lifts (S := T \ S) hd sdiff_subset (by rw [card_sdiff_of_subset sT,hT])
    intro x h
    obtain ⟨ht,hs⟩ := mem_sdiff.mp h
    exact ⟨k x,bLo x ht hs,hi x ht⟩
  · have sub : R \ S ⊆ T := sdiff_subset.trans rT
    apply gap_from_lifts (S := T \ (R \ S)) hd sdiff_subset (by rw [card_sdiff_of_subset sub,hT])
    intro x h
    obtain ⟨ht,hrs⟩ := mem_sdiff.mp h
    by_cases hs : x ∈ S
    · refine ⟨k x+1,phase_lo ht e3 _ ?_,?_⟩
      · rw [Int.cast_add,Int.cast_one,add_mul,one_mul]
        linarith [(hk x).1]
      · rw [Int.cast_add,Int.cast_one,add_mul,one_mul,← add_assoc]
        change f x + 2*π ≤ _
        linarith [bHi x hs]
    · have hr : x ∉ R := fun hx => hrs (mem_sdiff.mpr ⟨hx,hs⟩)
      refine ⟨k x,cLo x ht hr,?_⟩
      have aux := phase_hi ht e2 (k x - 1) (by rw [upper]; unfold f; linarith [(hk x).2])
      rw [upper] at aux
      change f x ≤ _
      linarith
  · apply gap_from_lifts hd rT (by rw [card_sdiff_of_subset rT]; omega)
    exact fun x h => ⟨k x,lo x (rT h),cHi x h⟩

end Twelve.Three
