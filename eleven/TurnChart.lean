module
public import TurnCover
@[expose] public section

/-!
# Box and frame-angle charts for the 2+3+3 arrangement

All six ordered bands constrain the three frame differences. Their
sum is exactly a full turn. A final reflection puts the third square
in an even-labelled box without requiring a strict ordering of the
reflected outer centers.
-/
namespace ElevenPilot.Mesh
open Real Twelve Twelve.Three StarterPanel GapPrice
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

structure Limits where
  l : ℤ
  u : ℤ

def bounds (S : Sheet) (i j z : ℕ) : Limits :=
  ⟨S.cost i (mate j) z,368640-S.cost j (mate i) (3-z)⟩

def close (x y z : Limits) : Limits :=
  ⟨max x.l (368640-y.u-z.u), min x.u (368640-y.l-z.l)⟩

structure Chart where
  q : Cell
  t : Cell
  u : Cell
  qt : Limits
  tu : Limits
  uq : Limits

def chart (S : Sheet) (i j k : ℕ) : Chart :=
  let x := bounds S i j 0
  let y := bounds S j k 1
  let z := bounds S k i 1
  ⟨(S.label i).w,(S.label j).w,(S.label k).w,close x y z,close y z x,close z x y⟩

def Chart.possible (w : Chart) : Bool :=
  decide (w.qt.l ≤ w.qt.u ∧ w.tu.l ≤ w.tu.u ∧ w.uq.l ≤ w.uq.u)

noncomputable section
variable {S : Sheet} {i j k : ℕ} {q t u : Square}

def Limits.holds (h : Limits) (a : ℝ) : Prop :=
  (h.l:ℝ)*turnUnit ≤ a ∧ a ≤ (h.u:ℝ)*turnUnit

def Chart.Contains (w : Chart) (q t u : Square) : Prop :=
  Fits w.q q ∧ Fits w.t t ∧ Fits w.u u ∧ w.qt.holds (t.θ-q.θ) ∧
    w.tu.holds (u.θ-t.θ) ∧ w.uq.holds (q.θ+2*π-u.θ)

theorem Limits.proper {x : Limits} {a : ℝ} (h : x.holds a) : x.l ≤ x.u :=
  Int.cast_le (R:=ℝ) |>.mp <| le_of_mul_le_mul_right (h.1.trans h.2) turnUnit_pos

theorem Chart.live {w : Chart} (h : w.Contains q t u) : w.possible = true := by
  obtain ⟨_,_,_,a,b,c⟩ := h
  rw [possible,decide_eq_true_eq]
  exact ⟨Limits.proper a,Limits.proper b,Limits.proper c⟩

structure Priced (S : Sheet) (i j k : ℕ) (q t u : Square) : Prop where
  qloc : Located S i q
  tloc : Located S j t
  uloc : Located S k u
  qt : (bounds S i j 0).holds (t.θ-q.θ)
  tu : (bounds S j k 1).holds (u.θ-t.θ)
  uq : (bounds S k i 1).holds (q.θ+2*π-u.θ)

theorem circle : 368640*turnUnit = 2*π := by unfold turnUnit; ring

theorem close_ok {a b c : ℝ} {x y z : Limits}
    (hx : x.holds a) (hy : y.holds b) (hz : z.holds c) (h : a+b+c=2*π) :
    (close x y z).holds a := by
  unfold close Limits.holds
  dsimp only
  push_cast
  constructor
  · rw [max_mul_of_nonneg _ _ turnUnit_pos.le]
    exact max_le hx.1 (by linarith only [circle,h,hy.2,hz.2])
  · rw [min_mul_of_nonneg _ _ turnUnit_pos.le]
    exact le_min hx.2 (by linarith only [circle,h,hy.1,hz.1])

theorem Priced.enclosed (h : Priced S i j k q t u) : (chart S i j k).Contains q t u :=
  ⟨h.qloc.direct.cell,h.tloc.direct.cell,h.uloc.direct.cell,
   close_ok h.qt h.tu h.uq (by ring),close_ok h.tu h.uq h.qt (by ring),
   close_ok h.uq h.qt h.tu (by ring)⟩

theorem reflected_bounds (S : Sheet) (i j z : ℕ) :
    bounds S (mate j) (mate i) z = bounds S i j z := by
  simp only [bounds,mate_twice]
  rw [S.symm _ i,S.symm _ j]

theorem Priced.flip (h : Priced S i j k q t u) :
    Priced S (mate j) (mate i) (mate k) (mirror t) (mirror q) (jump (mirror u) 1) := by
  refine ⟨h.tloc.flip,h.qloc.flip,h.uloc.flip.lift _,?_,?_,?_⟩
  · rw [reflected_bounds]
    simpa only [mirror,neg_sub_neg] using h.qt
  · rw [reflected_bounds]
    rw [show (jump (mirror u) 1).θ-(mirror q).θ=q.θ+2*π-u.θ by simp [jump,mirror]; ring]
    exact h.uq
  · rw [reflected_bounds]
    rw [show (mirror t).θ+2*π-(jump (mirror u) 1).θ=u.θ-t.θ by simp [jump,mirror]; ring]
    exact h.tu

theorem priced {O : Fin 8 → Square} {s : ℝ}
    (h : ThreeCore q t u O s 2 3 3) (hs : s ≤ R^2) (hv : S.Valid)
    (hi : Located S i q) (hj : Located S j t) (hk : Located S k u) : Priced S i j k q t u := by
  have qn := h.cycle.1.left
  have tn := h.cycle.1.right
  have un := h.cycle.2.1.right
  have qt := h.cycle.1.separated
  have tu := h.cycle.2.1.separated
  have uq := h.cycle.2.2.separated
  have tq : ∀ p, t.inside p → ¬ (jump q 1).inside p :=
    fun p a b => qt p ((jump_inside _ _ _).mp b) a
  have ut : ∀ p, u.inside p → ¬ (jump t 1).inside p :=
    fun p a b => tu p ((jump_inside _ _ _).mp b) a
  have qu : ∀ p, q.inside p → ¬ u.inside p :=
    fun p a b => uq p b ((jump_inside _ _ _).mpr a)
  have a := cost_lower (z:=0) (h.qtBand hs) qn tn qt hi.direct hj.reflected hv (by decide) rfl
  have b := cost_lower (z:=1) (h.tuBand hs) tn un tu hj.direct hk.reflected hv (by decide) rfl
  have c := cost_lower (z:=1) (h.uqBand hs) un (qn.jump 1) uq hk.direct
    (hi.lift 1).reflected hv (by decide) rfl
  have d := cost_lower (z:=3) (h.tqBand hs) tn (qn.jump 1) tq hj.direct
    (hi.lift 1).reflected hv (by decide) rfl
  have e := cost_lower (z:=2) (h.utBand hs) un (tn.jump 1) ut hk.direct
    (hj.lift 1).reflected hv (by decide) rfl
  have f := cost_lower (z:=2) (h.quBand hs) qn un qu hi.direct hk.reflected hv (by decide) rfl
  simp only [jump,Int.cast_one,one_mul] at c d e
  refine ⟨hi,hj,hk,⟨a,?_⟩,⟨b,?_⟩,⟨c,?_⟩⟩
  · norm_num [bounds]; linarith only [circle,d]
  · norm_num [bounds]; linarith only [circle,e]
  · norm_num [bounds]; linarith only [circle,f]

def Listed (S : Sheet) (q t u : Square) : Prop :=
  ∃ i j k, i < S.count ∧ j < S.count ∧ k < S.count ∧ k % 2 = 0 ∧
    (chart S i j k).possible = true ∧ (chart S i j k).Contains q t u

theorem Priced.listed (h : Priced S i j k q t u) (he : k % 2 = 0) : Listed S q t u :=
  ⟨i,j,k,h.qloc.direct.bound,h.tloc.direct.bound,h.uloc.direct.bound,he,Chart.live h.enclosed,h.enclosed⟩

theorem frontier {z : Tree} {O : Fin 8 → Square} {s : ℝ}
    (h : ThreeCore q t u O s 2 3 3) (hs : s ≤ R^2) (hv : S.Valid)
    (hc : verify S z initial = true) :
    Listed S q t u ∨ Listed S (mirror t) (mirror q) (jump (mirror u) 1) := by
  obtain ⟨hq,ht,hu⟩ := h.bounds hs
  obtain ⟨i,hi⟩ := covers hc hq
  obtain ⟨j,hj⟩ := covers hc ht
  obtain ⟨k,hk⟩ := covers hc hu
  have hp := priced h hs hv hi hj hk
  by_cases he : k % 2 = 0
  · exact .inl (hp.listed he)
  · exact .inr (hp.flip.listed (by unfold mate; split <;> omega))

end
end ElevenPilot.Mesh
