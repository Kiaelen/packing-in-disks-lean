module

public import ElevenFour

@[expose] public section

/-! ## Cyclic and reflection classes for four positive gaps of sum seven -/
namespace ElevenPilot
open Twelve Real
noncomputable section

theorem all4 (H : NoSeven) {Q : Fin 11 → Square} {s : ℝ} (p : Packing Q s)
    (hs : s ≤ (1107/500)^2) (hc : countIn Q = 4) :
    ∃ q t u v, FourCycleAll q t u v 1 1 1 4 ∨ FourCycleAll q t u v 1 1 2 3 ∨
      FourCycleAll q t u v 1 2 1 3 ∨ FourCycleAll q t u v 1 2 2 2 := by
  obtain ⟨q,t,u,v,a,b,c,d,h,he,ha,hb,hc',hd⟩ := all4_raw H p hs hc
  have e : a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
  rcases e with rfl | rfl | rfl | rfl
  · have e : b=1 ∨ b=2 ∨ b=3 ∨ b=4 := by omega
    rcases e with rfl | rfl | rfl | rfl
    · have e : c=1 ∨ c=2 ∨ c=3 ∨ c=4 := by omega
      rcases e with rfl | rfl | rfl | rfl
      · have e : d=4 := by omega
        subst d
        exact ⟨_,_,_,_,.inl h⟩
      · have e : d=3 := by omega
        subst d
        exact ⟨_,_,_,_,.inr (.inl h)⟩
      · have e : d=2 := by omega
        subst d
        exact ⟨_,_,_,_,.inr (.inl h.reverse.rotate.rotate)⟩
      · have e : d=1 := by omega
        subst d
        exact ⟨_,_,_,_,.inl h.rotate.rotate.rotate⟩
    · have e : c=1 ∨ c=2 ∨ c=3 := by omega
      rcases e with rfl | rfl | rfl
      · have e : d=3 := by omega
        subst d
        exact ⟨_,_,_,_,.inr (.inr (.inl h))⟩
      · have e : d=2 := by omega
        subst d
        exact ⟨_,_,_,_,.inr (.inr (.inr h))⟩
      · have e : d=1 := by omega
        subst d
        exact ⟨_,_,_,_,.inr (.inl h.rotate.rotate.rotate)⟩
    · have e : c=1 ∨ c=2 := by omega
      rcases e with rfl | rfl
      · have e : d=2 := by omega
        subst d
        exact ⟨_,_,_,_,.inr (.inr (.inl h.rotate.rotate))⟩
      · have e : d=1 := by omega
        subst d
        exact ⟨_,_,_,_,.inr (.inl h.reverse.rotate.rotate.rotate)⟩
    · have e : c=1 := by omega
      subst c
      have e : d=1 := by omega
      subst d
      exact ⟨_,_,_,_,.inl h.rotate.rotate⟩
  · have e : b=1 ∨ b=2 ∨ b=3 := by omega
    rcases e with rfl | rfl | rfl
    · have e : c=1 ∨ c=2 ∨ c=3 := by omega
      rcases e with rfl | rfl | rfl
      · have e : d=3 := by omega
        subst d
        exact ⟨_,_,_,_,.inr (.inl h.reverse.rotate)⟩
      · have e : d=2 := by omega
        subst d
        exact ⟨_,_,_,_,.inr (.inr (.inr h.rotate))⟩
      · have e : d=1 := by omega
        subst d
        exact ⟨_,_,_,_,.inr (.inr (.inl h.rotate.rotate.rotate))⟩
    · have e : c=1 ∨ c=2 := by omega
      rcases e with rfl | rfl
      · have e : d=2 := by omega
        subst d
        exact ⟨_,_,_,_,.inr (.inr (.inr h.rotate.rotate))⟩
      · have e : d=1 := by omega
        subst d
        exact ⟨_,_,_,_,.inr (.inr (.inr h.rotate.rotate.rotate))⟩
    · have e : c=1 := by omega
      subst c
      have e : d=1 := by omega
      subst d
      exact ⟨_,_,_,_,.inr (.inl h.rotate.rotate)⟩
  · have e : b=1 ∨ b=2 := by omega
    rcases e with rfl | rfl
    · have e : c=1 ∨ c=2 := by omega
      rcases e with rfl | rfl
      · have e : d=2 := by omega
        subst d
        exact ⟨_,_,_,_,.inr (.inl h.rotate)⟩
      · have e : d=1 := by omega
        subst d
        exact ⟨_,_,_,_,.inr (.inr (.inl h.rotate))⟩
    · have e : c=1 := by omega
      subst c
      have e : d=1 := by omega
      subst d
      exact ⟨_,_,_,_,.inr (.inl h.reverse)⟩
  · have e : b=1 := by omega
    subst b
    have e : c=1 := by omega
    subst c
    have e : d=1 := by omega
    subst d
    exact ⟨_,_,_,_,.inl h.rotate⟩

theorem plus4 (H : NoSeven) {Q : Fin 11 → Square} {s : ℝ} (p : Packing Q s)
    (hs : s ≤ (1107/500)^2) (hc : countIn Q = 4) :
    ∃ q t u v, FourCyclePlus q t u v 1 1 1 4 ∨ FourCyclePlus q t u v 1 1 2 3 ∨
      FourCyclePlus q t u v 1 2 1 3 ∨ FourCyclePlus q t u v 1 2 2 2 := by
  obtain ⟨q,t,u,v,h⟩ := all4 H p hs hc
  exact ⟨q,t,u,v,h.imp FourCycleAll.plus
    (fun x => x.imp FourCycleAll.plus (fun y => y.imp FourCycleAll.plus FourCycleAll.plus))⟩

theorem cycle4 (H : NoSeven) {Q : Fin 11 → Square} {s : ℝ} (p : Packing Q s)
    (hs : s ≤ (1107/500)^2) (hc : countIn Q = 4) :
    ∃ q t u v a b c d, FourCycle q t u v a b c d ∧ a+b+c+d=7 ∧
      1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ d := by
  obtain ⟨q,t,u,v,a,b,c,d,h,hh⟩ := all4_raw H p hs hc
  exact ⟨q,t,u,v,a,b,c,d,h.plus.adjacent,hh⟩

end
end ElevenPilot
