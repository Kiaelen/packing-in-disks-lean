module
public import ElevenBand
@[expose] public section

/-! ## Six bands in one lifted three-inner configuration -/
namespace ElevenPilot.ThreeCore
open Twelve Real StarterPanel
noncomputable section
set_option maxHeartbeats 1500000

variable {q t u : Square} {O : Fin 8 → Square} {s : ℝ} {a b c : ℕ}

def winding (O : Fin 8 → Square) (i : ℕ) : Square :=
  jump (O ⟨i%8,by omega⟩) (if i<8 then 0 else 1)

theorem winding_angle (O : Fin 8 → Square) (i : ℕ) :
    direction (winding O i) =
      direction (O ⟨i%8,by omega⟩) + (if i<8 then 0 else 2*π) := by
  rw [winding,jump_direction]
  split <;> simp

theorem wind_order (H : ThreeCore q t u O s a b c) {i j : ℕ}
    (hij : i ≤ j) (hj : j < 16) : direction (winding O i) ≤ direction (winding O j) := by
  rw [winding_angle,winding_angle]
  let x : Fin 8 := ⟨i%8,by omega⟩
  let y : Fin 8 := ⟨j%8,by omega⟩
  change direction (O x)+_ ≤ direction (O y)+_
  split_ifs with hi he
  · exact add_le_add (H.ordered (show x ≤ y by simp [x,y,Fin.le_def]; omega)) le_rfl
  · linarith only [(H.range x).2,(H.range y).1]
  · omega
  · exact add_le_add (H.ordered (show x ≤ y by simp [x,y,Fin.le_def]; omega)) le_rfl

structure Cut (O : Fin 8 → Square) (x : Square) (m : ℕ) : Prop where
  inner : Inner x
  other : ∀ i z, x.inside z → ¬(O i).inside z
  index : ∀ i, i < 16 → (direction (winding O i) < direction x ↔ i < m)

theorem first_cut (H : ThreeCore q t u O s a b c) {x : Square} {m : ℕ}
    (hm : m ≤ 8) (hi : Inner x) (hx : direction x ≤ direction q+2*π)
    (hy : ∀ i z, x.inside z → ¬(O i).inside z)
    (hz : ∀ i, direction (O i) < direction x ↔ i.val < m) : Cut O x m := by
  refine ⟨hi,hy,?_⟩
  intro i _
  rw [winding_angle]
  split
  · rw [add_zero,hz]
    dsimp
    omega
  · exact iff_of_false (by linarith only [hx,(H.range ⟨i%8,by omega⟩).1]) (by omega)

theorem next_cut (H : ThreeCore q t u O s a b c) {x : Square} {m : ℕ}
    (hx : direction q ≤ direction x) (h : Cut O x m) : Cut O (jump x 1) (8+m) := by
  refine ⟨h.inner,fun i z he => h.other i z ((jump_inside _ _ _).mp he),?_⟩
  intro i hi
  rw [winding_angle,jump_direction,Int.cast_one,one_mul]
  split
  · exact iff_of_true (by linarith only [hx,(H.range ⟨i%8,by omega⟩).2]) (by omega)
  · have he := h.index (i%8) (by omega)
    simp only [winding_angle,ite_eq_left (by omega : i%8<8),add_zero,Nat.mod_mod] at he
    rw [add_lt_add_iff_right,he]
    omega

theorem qCut (H : ThreeCore q t u O s a b c) : Cut O q 0 :=
  H.first_cut (by decide) H.cycle.1.innerLeft (by linarith [pi_pos]) H.qo
    (fun i => iff_of_false (not_lt.mpr (H.range i).1) (by omega))

theorem tCut (H : ThreeCore q t u O s a b c) : Cut O t a := by
  have h := H.cycle.2.1.ordered.trans H.cycle.2.2.ordered
  rw [jump_direction,Int.cast_one,one_mul] at h
  exact H.first_cut (by have := H.sum; omega) H.cycle.1.innerRight h H.toOuter H.beforeT

theorem uCut (H : ThreeCore q t u O s a b c) : Cut O u (a+b) := by
  have h := H.cycle.2.2.ordered
  rw [jump_direction,Int.cast_one,one_mul] at h
  exact H.first_cut (by have := H.sum; omega) H.cycle.2.1.innerRight h H.uo H.beforeU

def between (H : ThreeCore q t u O s a b c) (hs : s ≤ R^2)
    {x y : Square} {l r : ℕ} (hx : Cut O x l) (hy : Cut O y r)
    (n : ℕ) (he : l+n=r) (hn : n ≤ 8) (hr : r ≤ 16)
    (hop : direction y ≤ direction x+2*π) : Band x y n where
  site i := winding O (l+i.val)
  left := hx.inner
  right := hy.inner
  norm _ := (H.norm _).jump _
  outer i := H.outer ⟨(l+i.val)%8,by omega⟩
  far i := (H.farO ⟨(l+i.val)%8,by omega⟩).trans hs
  before i z hp ho := hx.other _ z hp ((jump_inside _ _ _).mp ho)
  after i z hp ho := hy.other _ z hp ((jump_inside _ _ _).mp ho)
  sep i j hij z hi hj := H.sep _ _ (by
    intro h; apply hij; apply Fin.ext; have h' := congrArg Fin.val h; dsimp at h'; omega)
    z ((jump_inside _ _ _).mp hi) ((jump_inside _ _ _).mp hj)
  ordered := by
    intro i j hij
    exact H.wind_order (by omega) (by omega)
  range i := by
    have hh := hx.index (l+i.val) (by omega)
    have ha := hy.index (l+i.val) (by omega)
    exact ⟨not_lt.mp (fun h => by have := hh.mp h; omega),(ha.mpr (by omega)).le⟩
  lap := hop

def qtBand (H : ThreeCore q t u O s a b c) (hs : s ≤ R^2) : Band q t a := by
  have hh := H.sum
  have h := H.cycle.2.1.ordered.trans H.cycle.2.2.ordered
  rw [jump_direction,Int.cast_one,one_mul] at h
  exact H.between hs H.qCut H.tCut _ (by omega) (by omega) (by omega) h

def tuBand (H : ThreeCore q t u O s a b c) (hs : s ≤ R^2) : Band t u b := by
  have hh := H.sum
  have h := H.cycle.2.2.ordered
  rw [jump_direction,Int.cast_one,one_mul] at h
  exact H.between hs H.tCut H.uCut _ rfl (by omega) (by omega) (by linarith only [h,H.cycle.1.ordered])

def uqBand (H : ThreeCore q t u O s a b c) (hs : s ≤ R^2) : Band u (jump q 1) c := by
  have hh := H.sum
  exact H.between hs H.uCut (H.next_cut le_rfl H.qCut) _ (by omega) (by omega) (by omega)
    (by rw [jump_direction,Int.cast_one,one_mul]; linarith only [H.cycle.1.ordered,H.cycle.2.1.ordered])

def tqBand (H : ThreeCore q t u O s a b c) (hs : s ≤ R^2) : Band t (jump q 1) (b+c) := by
  have hh := H.sum
  exact H.between hs H.tCut (H.next_cut le_rfl H.qCut) _ (by omega) (by omega) (by omega)
    (by rw [jump_direction,Int.cast_one,one_mul]; linarith only [H.cycle.1.ordered])

def utBand (H : ThreeCore q t u O s a b c) (hs : s ≤ R^2) : Band u (jump t 1) (c+a) := by
  have hh := H.sum
  exact H.between hs H.uCut (H.next_cut H.cycle.1.ordered H.tCut) _ (by omega) (by omega) (by omega)
    (by rw [jump_direction,Int.cast_one,one_mul]; linarith only [H.cycle.2.1.ordered])

def quBand (H : ThreeCore q t u O s a b c) (hs : s ≤ R^2) : Band q u (a+b) := by
  have hh := H.sum
  have h := H.cycle.2.2.ordered
  rw [jump_direction,Int.cast_one,one_mul] at h
  exact H.between hs H.qCut H.uCut _ (by omega) (by omega) (by omega) h

end
end ElevenPilot.ThreeCore
