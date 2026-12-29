module
public import ElevenCore

@[expose] public section
/-!
# Keeping the original eleven tiles through the cut in the circle

The predicates below keep the interior of every selected tile, even
when its angle is changed by an integer number of full turns.
-/
namespace ElevenPilot
open Twelve Real Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

def Chosen (Q : Fin 11 → Square) (q : Square) : Prop :=
  ∃ i, ∀ z, q.inside z ↔ (Q i).inside z

def Source (Q : Fin 11 → Square) (q t u : Square) (O : Fin 8 → Square) : Prop :=
  Chosen Q q ∧ Chosen Q t ∧ Chosen Q u ∧ ∀ i, Chosen Q (O i)

variable {Q : Fin 11 → Square} {s : ℝ} {i j l : Fin 11}

theorem scene_source (p : Packing Q s) (hs : s ≤ (1107/500)^2) :
    ∃ Y : Fin 11 → Square, Scene Y s ∧ countIn Y = countIn Q ∧ ∀ i, Chosen Q (Y i) := by
  obtain ⟨Z,P,hz,hc,hz'⟩ := normalize_general p hs
  have shift (i : Fin 11) : ∃ k : ℤ,
      0 ≤ direction (jump (Z i) k) ∧ direction (jump (Z i) k) < 2*π := by
    obtain ⟨m,ha,_⟩ := existsUnique_sub_zsmul_mem_Ico
      (show 0 < 2*π by positivity) (direction (Z i)) 0
    refine ⟨-m,?_⟩
    simpa only [jump_direction,Int.cast_neg,neg_mul,←sub_eq_add_neg,zsmul_eq_mul,
      Set.mem_Ico,zero_add] using ha
  choose k hk using shift
  refine ⟨fun i => jump (Z i) (k i),⟨fun i => (hz i).jump _,fun i =>
    (containment (Z i) _).mp (P.1 i),?_,hk⟩,?_,?_⟩
  · intro i j hij z hi hj
    exact P.2 i j hij z ((jump_inside _ _ _).mp hi) ((jump_inside _ _ _).mp hj)
  · simpa only [countIn,jump_inner] using hc

  · exact fun i => ⟨i,fun z => (jump_inside _ _ _).trans (hz' i z)⟩

theorem Scene.recorded {X : Fin 11 → Square} (P : Scene Q s) (h : ∀ k, Chosen X (Q k)) {x y : ℤ} {a b c : ℕ} (ho : (outside Q).card = 8)
    (hcy : ThreeCycle (Q i) (jump (Q j) x) (jump (Q l) y) a b c) (hs : a+b+c=8)
    (hj : (block Q i j x).card = a) (hl : (block Q i l y).card = a+b) :
    ∃ O, ThreeCore (Q i) (jump (Q j) x) (jump (Q l) y) O s a b c ∧
      Source X (Q i) (jump (Q j) x) (jump (Q l) y) O := by
  let α := direction (Q i)
  let O := fun k => forward α (Q k)
  obtain ⟨g,hg,hm,hd⟩ := sorted_indices (fun k => direction (O k)) (outside Q) ho.ge
  have hr (n : Fin 11) (p : ℤ) (t : Fin 8) :
      direction (O (g t)) < direction (jump (Q n) p) ↔ t.val < (block Q i n p).card :=
    ordered_prefix (outside Q) (fun k => direction (O k)) g ho hg hm hd _ t
  have jj (n : Fin 11) (p : ℤ) : Chosen X (jump (Q n) p) := by
    obtain ⟨w,hh⟩ := h n
    exact ⟨w,fun z => (jump_inside _ _ _).trans (hh z)⟩
  have oo (k : Fin 8) : Chosen X (O (g k)) := by
    obtain ⟨w,hh⟩ := h (g k)
    exact ⟨w,fun z => (forward_inside _ _ _).trans (hh z)⟩
  refine ⟨fun k => O (g k),⟨hcy,hs,P.wall _,P.wall _,P.wall _,?_,
    fun k => forward_norm _ (P.norm _),?_,?_,?_,?_,?_,hd,
    fun k => P.forward_range _ _,?_,?_⟩,h i,jj j x,jj l y,oo⟩
  · intro k
    exact (forward_far _ _).trans_le (P.wall (g k))
  · exact fun k e => (mem_outside _).mp (hm k) ((forward_inner _ _).mp e)
  · exact fun k => P.inner_sep α hcy.1.innerLeft (hm k)
  · exact fun k z h => P.inner_sep α (i:=j) hcy.1.innerRight (hm k) z ((jump_inside _ _ _).mp h)
  · exact fun k z h => P.inner_sep α (i:=l) hcy.2.1.innerRight (hm k) z ((jump_inside _ _ _).mp h)
  · exact fun k n h => P.forward_sep α (hg.ne h)
  · intro t; simpa only [hj] using hr j x t
  · intro t; simpa only [hl] using hr l y t

theorem all3_source (H : NoSeven) (p : Packing Q s)
    (hs : s ≤ (1107/500)^2) (hc : countIn Q = 3) :
    ∃ q t u a b c, a+b+c=8 ∧ 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧
      (∃ O, ThreeCore q t u O s a b c ∧ Source Q q t u O) ∧
      (∃ O, ThreeCore t u (jump q 1) O s b c a ∧ Source Q t u (jump q 1) O) ∧
      (∃ O, ThreeCore u (jump q 1) (jump t 1) O s c a b ∧ Source Q u (jump q 1) (jump t 1) O) := by
  obtain ⟨Y,P,hn,hy⟩ := scene_source p hs
  have hout : (outside Y).card = 8 := by have := outside_card Y; omega
  obtain ⟨g,hg,hi,hm⟩ := select_inner (hn.trans hc)
  have d01 : direction (Y (g 0)) ≤ direction (Y (g 1)) := hm (show 0 ≤ (1:Fin 3) by decide)
  have d12 : direction (Y (g 1)) ≤ direction (Y (g 2)) := hm (show 1 ≤ (2:Fin 3) by decide)
  have d02 := d01.trans d12
  have r01 := rank_mono d01
  have r12 := rank_mono d12
  have r2 := rank_bound Y (g 2)
  let a := rank Y (g 1) - rank Y (g 0)
  let b := rank Y (g 2) - rank Y (g 1)
  let c := rank Y (g 0) + 8 - rank Y (g 2)
  have h01 : rank Y (g 0) + a = rank Y (g 1) := by unfold a; omega
  have h12 : rank Y (g 1) + b = rank Y (g 2) := by unfold b; omega
  have h20 : rank Y (g 2) + c = rank Y (g 0) + (outside Y).card := by unfold c; omega
  have g01 := P.direct H (hi 0) (hi 1) (hg.ne (by decide)) d01 h01
  have g12 := P.direct H (hi 1) (hi 2) (hg.ne (by decide)) d12 h12
  have g20 := P.wrap H (hi 2) (hi 0) (hg.ne (by decide)) d02 h20
  have cy : ThreeCycle (Y (g 0)) (Y (g 1)) (Y (g 2)) a b c := ⟨g01.1,g12.1,g20.1⟩
  have cnt (l r : Fin 3) (h : direction (Y (g l)) ≤ direction (Y (g r))) :
      rank Y (g l) + (block Y (g l) (g r) 0).card = rank Y (g r) ∧
      rank Y (g r) + (block Y (g r) (g l) 1).card = rank Y (g l) + 8 := by
    have he := P.count_block (i:=g l) (j:=g r) (k:=0) (.inl ⟨rfl,h⟩)
    have hf := P.count_block (i:=g r) (j:=g l) (k:=1) (.inr ⟨rfl,h⟩)
    norm_num [hout] at he hf
    exact ⟨he,hf⟩
  have c01 := cnt 0 1 d01
  have c12 := cnt 1 2 d12
  have c02 := cnt 0 2 d02
  refine ⟨Y (g 0),Y (g 1),Y (g 2),a,b,c,by omega,by omega,by omega,by omega,?_,?_,?_⟩
  · have hh := P.recorded hy (i:=g 0) (j:=g 1) (l:=g 2) (x:=0) (y:=0) (a:=a) (b:=b) (c:=c)
      hout (by simpa only [jump_zero] using cy) (by omega) (by omega) (by omega)
    simpa only [jump_zero] using hh
  · have hh := P.recorded hy (i:=g 1) (j:=g 2) (l:=g 0) (x:=0) (y:=1) (a:=b) (b:=c) (c:=a)
      hout (by simpa only [jump_zero] using cy.rotate) (by omega) (by omega) (by omega)
    simpa only [jump_zero] using hh
  · exact P.recorded hy hout cy.rotate.rotate (by omega) (by omega) (by omega)

theorem core_source (H : NoSeven) (p : Packing Q s)
    (hs : s ≤ (1107/500)^2) (hc : countIn Q = 3) :
    ∃ q t u O, Source Q q t u O ∧
      (ThreeCore q t u O s 2 2 4 ∨ ThreeCore q t u O s 2 3 3) := by
  obtain ⟨q,t,u,a,b,c,hs',ha,hb,hc',⟨X,hx⟩,⟨Y,hy⟩,⟨Z,hz⟩⟩ := all3_source H p hs hc
  have hh : (a=2 ∧ b=2 ∧ c=4) ∨ (a=2 ∧ b=4 ∧ c=2) ∨ (a=4 ∧ b=2 ∧ c=2) ∨
      (a=2 ∧ b=3 ∧ c=3) ∨ (a=3 ∧ b=2 ∧ c=3) ∨ (a=3 ∧ b=3 ∧ c=2) := by omega
  rcases hh with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨_,_,_,_,hx.2,.inl hx.1⟩
  · exact ⟨_,_,_,_,hz.2,.inl hz.1⟩
  · exact ⟨_,_,_,_,hy.2,.inl hy.1⟩
  · exact ⟨_,_,_,_,hx.2,.inr hx.1⟩
  · exact ⟨_,_,_,_,hy.2,.inr hy.1⟩
  · exact ⟨_,_,_,_,hz.2,.inr hz.1⟩

end
end ElevenPilot
