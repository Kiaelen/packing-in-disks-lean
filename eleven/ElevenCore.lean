module

public import ElevenCycle

@[expose] public section

/-! ## One list of eight outer witnesses, preserving every pair constraint -/
namespace ElevenPilot
open Twelve Real Finset
noncomputable section
open scoped Classical

theorem ordered_prefix {I : Type} {n : ℕ} (U : Finset I) (f : I → ℝ)
    (g : Fin n → I) (hc : U.card=n) (hg : Function.Injective g)
    (hm : ∀ i, g i ∈ U) (hd : Monotone (fun i => f (g i))) (v : ℝ) (i : Fin n) :
    f (g i) < v ↔ i.val < (U.filter (fun j => f j < v)).card := by
  constructor
  · intro h
    have he : (Iic i).image g ⊆ U.filter (fun j => f j < v) := by
      intro k hk
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
      exact mem_filter.mpr ⟨hm j,lt_of_le_of_lt (hd (mem_Iic.mp hj)) h⟩
    have ht := card_le_card he
    rw [card_image_of_injective _ hg,Fin.card_Iic] at ht
    exact ht
  · intro h
    by_contra! hh
    have he : (Ici i).image g ⊆ U.filter (fun j => ¬f j < v) := by
      intro k hk
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
      exact mem_filter.mpr ⟨hm j,not_lt.mpr (hh.trans (hd (mem_Ici.mp hj)))⟩
    have ht := card_le_card he
    rw [card_image_of_injective _ hg,Fin.card_Ici] at ht
    have hs := card_filter_add_card_filter_not (s:=U) (fun j => f j < v)
    omega

variable {Q : Fin 11 → Square} {s : ℝ} {i j l : Fin 11}

theorem Scene.attach (P : Scene Q s) {x y : ℤ} {a b c : ℕ} (ho : (outside Q).card = 8)
    (hcy : ThreeCycle (Q i) (jump (Q j) x) (jump (Q l) y) a b c) (hs : a+b+c=8)
    (hj : (block Q i j x).card = a) (hl : (block Q i l y).card = a+b) :
    ∃ O, ThreeCore (Q i) (jump (Q j) x) (jump (Q l) y) O s a b c := by
  let α := direction (Q i)
  let O := fun k => forward α (Q k)
  obtain ⟨g,hg,hm,hd⟩ := sorted_indices (fun k => direction (O k)) (outside Q) ho.ge
  have hr (n : Fin 11) (p : ℤ) (t : Fin 8) :
      direction (O (g t)) < direction (jump (Q n) p) ↔ t.val < (block Q i n p).card :=
    ordered_prefix (outside Q) (fun k => direction (O k)) g ho hg hm hd _ t
  refine ⟨fun k => O (g k),hcy,hs,P.wall _,P.wall _,P.wall _,?_,
    fun k => forward_norm _ (P.norm _),?_,?_,?_,?_,?_,hd,
    fun k => P.forward_range _ _,?_,?_⟩
  · intro k
    exact (forward_far _ _).trans_le (P.wall (g k))
  · exact fun k e => (mem_outside _).mp (hm k) ((forward_inner _ _).mp e)
  · exact fun k => P.inner_sep α hcy.1.innerLeft (hm k)
  · exact fun k z h => P.inner_sep α (i:=j) hcy.1.innerRight (hm k) z ((jump_inside _ _ _).mp h)
  · exact fun k z h => P.inner_sep α (i:=l) hcy.2.1.innerRight (hm k) z ((jump_inside _ _ _).mp h)
  · exact fun k n h => P.forward_sep α (hg.ne h)
  · intro t; simpa only [hj] using hr j x t
  · intro t; simpa only [hl] using hr l y t

theorem all3_raw (H : NoSeven) (p : Packing Q s)
    (hs : s ≤ (1107/500)^2) (hc : countIn Q = 3) :
    ∃ q t u a b c, a+b+c=8 ∧ 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧
      (∃ O, ThreeCore q t u O s a b c) ∧
      (∃ O, ThreeCore t u (jump q 1) O s b c a) ∧
      (∃ O, ThreeCore u (jump q 1) (jump t 1) O s c a b) := by
  obtain ⟨Y,P,hn⟩ := obtain_scene p hs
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
  · have hh := P.attach (i:=g 0) (j:=g 1) (l:=g 2) (x:=0) (y:=0) (a:=a) (b:=b) (c:=c)
      hout (by simpa only [jump_zero] using cy) (by omega) (by omega) (by omega)
    simpa only [jump_zero] using hh
  · have hh := P.attach (i:=g 1) (j:=g 2) (l:=g 0) (x:=0) (y:=1) (a:=b) (b:=c) (c:=a)
      hout (by simpa only [jump_zero] using cy.rotate) (by omega) (by omega) (by omega)
    simpa only [jump_zero] using hh
  · exact P.attach hout cy.rotate.rotate (by omega) (by omega) (by omega)

theorem core3 (H : NoSeven) (p : Packing Q s)
    (hs : s ≤ (1107/500)^2) (hc : countIn Q = 3) :
    ∃ q t u O, ThreeCore q t u O s 2 2 4 ∨ ThreeCore q t u O s 2 3 3 := by
  obtain ⟨q,t,u,a,b,c,hs',ha,hb,hc',⟨X,hx⟩,⟨Y,hy⟩,⟨Z,hz⟩⟩ := all3_raw H p hs hc
  have hh : (a=2 ∧ b=2 ∧ c=4) ∨ (a=2 ∧ b=4 ∧ c=2) ∨ (a=4 ∧ b=2 ∧ c=2) ∨
      (a=2 ∧ b=3 ∧ c=3) ∨ (a=3 ∧ b=2 ∧ c=3) ∨ (a=3 ∧ b=3 ∧ c=2) := by omega
  rcases hh with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨_,_,_,_,.inl hx⟩
  · exact ⟨_,_,_,_,.inl hz⟩
  · exact ⟨_,_,_,_,.inl hy⟩
  · exact ⟨_,_,_,_,.inr hx⟩
  · exact ⟨_,_,_,_,.inr hy⟩
  · exact ⟨_,_,_,_,.inr hz⟩

theorem cycle3 (H : NoSeven) (p : Packing Q s)
    (hs : s ≤ (1107/500)^2) (hc : countIn Q = 3) :
    ∃ q t u, ThreeCycle q t u 2 2 4 ∨ ThreeCycle q t u 2 3 3 := by
  obtain ⟨q,t,u,O,h⟩ := core3 H p hs hc
  exact ⟨q,t,u,h.imp ThreeCore.cycle ThreeCore.cycle⟩

end
end ElevenPilot
