module

public import DiskGeometry

@[expose] public section
/-!
# Seven angular markers and three forbidden intervals

Represent a marker by a lift just past the first left endpoint. Cut
the seven lifts into three classes at the other two left endpoints.
This works even when forbidden intervals overlap or shrink to points.
The three complementary bounds use the very same partition.
-/
namespace Twelve.Three
open Real Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

def Gap (X Y U L : ℝ) (k : ℕ) : Prop :=
  k=0 ∨ X+U+((k:ℝ)-1)*(π/4) ≤ Y+L

def Free (T : Finset ℝ) (A L U : ℝ) : Prop :=
  ∀ x ∈ T, ∀ k : ℤ, x+k*(2*π) ≤ A+L ∨ A+U ≤ x+k*(2*π)

def Spaced (T : Finset ℝ) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, ∀ k : ℤ, x ≠ y → π/4 ≤ |x - (y+k*(2*π))|

private lemma span (S : Finset ℝ) (f : ℝ → ℝ) (l r : ℝ)
    (hs : S.Nonempty) (lower : ∀ x ∈ S, l ≤ f x)
    (upper : ∀ x ∈ S, f x ≤ r)
    (sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → π/4 ≤ |f x - f y|) :
    l + ((S.card : ℝ)-1)*(π/4) ≤ r := by
  induction S using Finset.strongInductionOn generalizing l with
  | _ S ih =>
    obtain ⟨x,hx,hmin⟩ := exists_min_image S f hs
    have hc := card_erase_add_one hx
    by_cases he : (S.erase x).Nonempty
    · have lo (y) (hy : y ∈ S.erase x) : l + π/4 ≤ f y := by
        obtain ⟨hne,h⟩ := mem_erase.mp hy
        have a := sep y h x hx hne
        rw [abs_of_nonneg (sub_nonneg.mpr (hmin y h))] at a
        linarith [lower x hx]
      have eq := ih (S.erase x) (erase_ssubset hx) _ he lo
        (fun y hy => upper y (mem_of_mem_erase hy))
        (fun y hy z hz => sep y (mem_of_mem_erase hy) z (mem_of_mem_erase hz))
      rw [← hc,Nat.cast_add,Nat.cast_one]
      linarith
    · rw [not_nonempty_iff_eq_empty.mp he,card_empty,zero_add] at hc
      rw [← hc,Nat.cast_one,sub_self,zero_mul,add_zero]
      exact (lower x hx).trans (upper x hx)

theorem gap_from_lifts {T S : Finset ℝ} (hd : Spaced T) (sub : S ⊆ T)
    {X Y U L : ℝ} {a : ℕ} (ca : S.card = a)
    (h : ∀ x ∈ S, ∃ k : ℤ, X+U ≤ x+k*(2*π) ∧ x+k*(2*π) ≤ Y+L) :
    Gap X Y U L a := by
  subst a
  by_cases hs : S.card = 0
  · exact Or.inl hs
  have av (x : ℝ) : ∃ k : ℤ, x ∈ S → X+U ≤ x+k*(2*π) ∧ x+k*(2*π) ≤ Y+L := by
    by_cases hx : x ∈ S
    · obtain ⟨k,hk⟩ := h x hx
      exact ⟨k,fun _ => hk⟩
    · exact ⟨0,fun h => (hx h).elim⟩
  choose k hk using av
  right
  apply span S (fun x => x+k x*(2*π)) _ _ (card_pos.mp (Nat.pos_of_ne_zero hs))
    (fun x hx => (hk x hx).1) (fun x hx => (hk x hx).2)
  intro x hx y hy ne
  have aux := hd x (sub hx) y (sub hy) (k y - k x) ne
  rw [Int.cast_sub] at aux
  convert aux using 2
  ring

theorem three_markers (A B C : ℝ)
    (hAB : A+π/9 < B) (hBC : B+π/9 < C) (hCA : C+π/9 < A+2*π)
    (L1 U1 L2 U2 L3 U3 : ℝ)
    (h1 : L1 ≤ U1 ∧ L1 ≤ 55*π/180 ∧ 35*π/180 ≤ U1)
    (h2 : L2 ≤ U2 ∧ L2 ≤ 55*π/180 ∧ 35*π/180 ≤ U2)
    (h3 : L3 ≤ U3 ∧ L3 ≤ 55*π/180 ∧ 35*π/180 ≤ U3)
    (T : Finset ℝ) (hT : T.card = 7) (hd : Spaced T)
    (e1 : Free T A L1 U1) (e2 : Free T B L2 U2) (e3 : Free T C L3 U3) :
    ∃ a b c : ℕ, a+b+c=7 ∧ Gap A B U1 L2 a ∧ Gap B C U2 L3 b ∧
      Gap C (A+2*π) U3 L1 c ∧ Gap B (A+2*π) U2 L1 (7-a) ∧
      Gap C (B+2*π) U3 L2 (7-b) ∧ Gap A C U1 L3 (7-c) := by
  have lift (x : ℝ) : ∃ k : ℤ, A+L1 < x+k*(2*π) ∧ x+k*(2*π) ≤ A+L1+2*π := by
    obtain ⟨m,⟨lo,hi⟩,_⟩ :=
      existsUnique_sub_zsmul_mem_Ioc (show 0 < 2*π by positivity) x (A+L1)
    refine ⟨-m,?_⟩
    simp only [zsmul_eq_mul] at lo hi
    rw [Int.cast_neg,neg_mul,← sub_eq_add_neg]
    exact ⟨lo,hi⟩
  choose k hk using lift
  let f (x : ℝ) := x+k x*(2*π)
  have lo (x) (hx : x ∈ T) : A+U1 ≤ f x :=
    (e1 x hx (k x)).resolve_left (not_le.mpr (hk x).1)
  have hi (x) : f x ≤ A+2*π+L1 := by
    change x+k x*(2*π) ≤ _
    linarith [(hk x).2]
  let S := T.filter (fun x => f x ≤ B+L2)
  let R := T.filter (fun x => f x ≤ C+L3)
  have sT : S ⊆ T := filter_subset _ _
  have rT : R ⊆ T := filter_subset _ _
  have sr : S ⊆ R := by
    intro x h
    obtain ⟨hx,hb⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨hx,?_⟩
    have ht : f x ≤ B + L2 := hb
    exact (e3 x hx (k x)).resolve_right (not_le.mpr (show f x < C+U3 by linarith))
  have bLo (x) (hx : x ∈ T) (h : x ∉ S) : B+U2 ≤ f x :=
    (e2 x hx (k x)).resolve_left (fun he => h (mem_filter.mpr ⟨hx,he⟩))
  have cLo (x) (hx : x ∈ T) (h : x ∉ R) : C+U3 ≤ f x :=
    (e3 x hx (k x)).resolve_left (fun he => h (mem_filter.mpr ⟨hx,he⟩))
  have bHi (x) (hx : x ∈ S) : f x ≤ B+L2 := (mem_filter.mp hx).2
  have cHi (x) (hx : x ∈ R) : f x ≤ C+L3 := (mem_filter.mp hx).2
  have sz := card_le_card sr
  have rz := card_le_card rT
  refine ⟨S.card,(R \ S).card,(T \ R).card,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [card_sdiff_of_subset sr,card_sdiff_of_subset rT]; omega
  · apply gap_from_lifts hd sT rfl
    exact fun x h => ⟨k x,lo x (sT h),bHi x h⟩
  · apply gap_from_lifts hd (sdiff_subset.trans rT) rfl
    intro x h
    obtain ⟨hr,hs⟩ := mem_sdiff.mp h
    exact ⟨k x,bLo x (rT hr) hs,cHi x hr⟩
  · apply gap_from_lifts hd sdiff_subset rfl
    intro x h
    obtain ⟨ht,hr⟩ := mem_sdiff.mp h
    exact ⟨k x,cLo x ht hr,hi x⟩
  · apply gap_from_lifts (S := T \ S) hd sdiff_subset (by rw [card_sdiff_of_subset sT,hT])
    intro x h
    obtain ⟨ht,hs⟩ := mem_sdiff.mp h
    exact ⟨k x,bLo x ht hs,hi x⟩
  · have sub : R \ S ⊆ T := sdiff_subset.trans rT
    apply gap_from_lifts (S := T \ (R \ S)) hd sdiff_subset
      (by rw [card_sdiff_of_subset sub,hT])
    intro x h
    obtain ⟨ht,hrs⟩ := mem_sdiff.mp h
    by_cases hs : x ∈ S
    · refine ⟨k x + 1,?_⟩
      rw [Int.cast_add,Int.cast_one,add_mul,one_mul,← add_assoc]
      change C + U3 ≤ f x + 2*π ∧ f x + 2*π ≤ _
      constructor
      · have aux := e3 x ht (k x+1)
        rw [Int.cast_add,Int.cast_one,add_mul,one_mul,← add_assoc] at aux
        exact aux.resolve_left (not_le.mpr (show C+L3 < f x+2*π by linarith [lo x ht]))
      · linarith [bHi x hs]
    · have hr : x ∉ R := fun hx => hrs (mem_sdiff.mpr ⟨hx,hs⟩)
      refine ⟨k x,cLo x ht hr,?_⟩
      have aux := e2 x ht (k x - 1)
      rw [Int.cast_sub,Int.cast_one,sub_mul,one_mul,← add_sub_assoc] at aux
      change f x - 2*π ≤ _ ∨ _ ≤ f x - 2*π at aux
      change f x ≤ _
      rcases aux with hl|hl <;> linarith [hi x]
  · apply gap_from_lifts hd rT (by rw [card_sdiff_of_subset rT]; omega)
    exact fun x h => ⟨k x,lo x (rT h),cHi x h⟩

end
end Twelve.Three
