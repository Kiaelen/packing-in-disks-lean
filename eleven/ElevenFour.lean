module

public import ElevenCycle

@[expose] public section

/-! ## Four inner squares and all twelve directed paths -/
namespace ElevenPilot
open Twelve Real Finset
noncomputable section

structure FourCycleAll (q t u v : Square) (a b c d : ℕ) : Prop where
  plus : FourCyclePlus q t u v a b c d
  tq : Gap t (jump q 1) (b+c+d)
  ut : Gap u (jump t 1) (c+d+a)
  vu : Gap v (jump u 1) (d+a+b)
  qv : Gap q v (a+b+c)

theorem FourCycleAll.rotate {q t u v : Square} {a b c d : ℕ}
    (h : FourCycleAll q t u v a b c d) :
    FourCycleAll t u v (jump q 1) b c d a :=
  ⟨h.plus.rotate,h.ut,h.vu,h.qv.shift 1,h.tq⟩

theorem FourCycleAll.reverse {q t u v : Square} {a b c d : ℕ}
    (h : FourCycleAll q t u v a b c d) :
    FourCycleAll (mirror (jump q 1)) (mirror v) (mirror u) (mirror t) d c b a := by
  refine ⟨h.plus.reverse,?_,?_,?_,?_⟩
  · rw [mirror_shift,show c+b+a=a+b+c by omega]
    exact h.qv.reverse
  · have hh := h.vu.reverse.shift 1
    rwa [mirror_shift,show d+a+b=b+a+d by omega] at hh
  · have hh := h.ut.reverse.shift 1
    rwa [mirror_shift,show c+d+a=a+d+c by omega] at hh
  · rw [show d+c+b=b+c+d by omega]
    exact h.tq.reverse

theorem all4_raw (H : NoSeven) {Q : Fin 11 → Square} {s : ℝ} (p : Packing Q s)
    (hs : s ≤ (1107/500)^2) (hc : countIn Q = 4) :
    ∃ q t u v a b c d, FourCycleAll q t u v a b c d ∧ a+b+c+d=7 ∧
      1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ d := by
  obtain ⟨Y,P,hn⟩ := obtain_scene p hs
  have hout : (outside Y).card = 7 := by have := outside_card Y; omega
  obtain ⟨g,hg,hi,hm⟩ := select_inner (hn.trans hc)
  have d01 : direction (Y (g 0)) ≤ direction (Y (g 1)) := hm (show 0 ≤ (1:Fin 4) by decide)
  have d12 : direction (Y (g 1)) ≤ direction (Y (g 2)) := hm (show 1 ≤ (2:Fin 4) by decide)
  have d23 : direction (Y (g 2)) ≤ direction (Y (g 3)) := hm (show 2 ≤ (3:Fin 4) by decide)
  have d02 := d01.trans d12
  have d13 := d12.trans d23
  have d03 := d02.trans d23
  have r01 := rank_mono d01
  have r12 := rank_mono d12
  have r23 := rank_mono d23
  have r3 := rank_bound Y (g 3)
  let a := rank Y (g 1) - rank Y (g 0)
  let b := rank Y (g 2) - rank Y (g 1)
  let c := rank Y (g 3) - rank Y (g 2)
  let d := rank Y (g 0) + 7 - rank Y (g 3)
  have h01 := P.direct H (hi 0) (hi 1) (hg.ne (by decide)) d01 (m:=a) (by unfold a; omega)
  have h12 := P.direct H (hi 1) (hi 2) (hg.ne (by decide)) d12 (m:=b) (by unfold b; omega)
  have h23 := P.direct H (hi 2) (hi 3) (hg.ne (by decide)) d23 (m:=c) (by unfold c; omega)
  have h30 := P.wrap H (hi 3) (hi 0) (hg.ne (by decide)) d03 (m:=d) (by unfold d; omega)
  refine ⟨Y (g 0),Y (g 1),Y (g 2),Y (g 3),a,b,c,d,⟨⟨⟨h01.1,h12.1,h23.1,h30.1⟩,
    ?_,?_,?_,?_⟩,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · exact (P.direct H (hi 0) (hi 2) (hg.ne (by decide)) d02 (m:=a+b) (by unfold a b; omega)).1
  · exact (P.direct H (hi 1) (hi 3) (hg.ne (by decide)) d13 (m:=b+c) (by unfold b c; omega)).1
  · exact (P.wrap H (hi 2) (hi 0) (hg.ne (by decide)) d02 (m:=c+d) (by unfold c d; omega)).1
  · exact (P.wrap H (hi 3) (hi 1) (hg.ne (by decide)) d13 (m:=d+a) (by unfold d a; omega)).1
  · exact (P.wrap H (hi 1) (hi 0) (hg.ne (by decide)) d01 (m:=b+c+d) (by unfold b c d; omega)).1
  · exact (P.wrap H (hi 2) (hi 1) (hg.ne (by decide)) d12 (m:=c+d+a) (by unfold c d a; omega)).1
  · exact (P.wrap H (hi 3) (hi 2) (hg.ne (by decide)) d23 (m:=d+a+b) (by unfold d a b; omega)).1
  · exact (P.direct H (hi 0) (hi 3) (hg.ne (by decide)) d03 (m:=a+b+c)
      (by unfold a b c; omega)).1
  · unfold a b c d; omega
  · have := h01.2; omega
  · have := h12.2; omega
  · have := h23.2; omega
  · have := h30.2; omega

end
end ElevenPilot
