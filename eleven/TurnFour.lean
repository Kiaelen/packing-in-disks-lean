module
public import TurnChart
@[expose] public section

/-!
# The remaining four-step band for the 2+2+4 pattern

The same location cover and length-two and length-six prices as in the
2+3+3 pattern suffice. This table adds the cost at a midpoint of the
length-four band. It is symmetric after reflecting the second endpoint.
-/
namespace ElevenPilot.Mesh.Four
open Real Twelve Twelve.Three StarterPanel GapPrice
set_option maxHeartbeats 2000000

structure Prices where
  row : ℕ → Row

def verifyPair (S : Sheet) (T : Prices) (i j : ℕ) : Bool :=
  let L := S.label i
  let M := S.label j
  let r := T.row i
  let l := Packed.read r.raw j
  let u := Packed.read r.lower j
  decide (j < i) ||
    (join P256.table 2 2 L.p M.p l && TurnJump.test L.w (reflect M.w) l u)

def verifyRow (S : Sheet) (T : Prices) (i : ℕ) : Bool :=
  each S.count (verifyPair S T i)

def Prices.cost (T : Prices) (i j : ℕ) : ℤ :=
  Packed.read (T.row (min i j)).lower (max i j)

def Prices.Valid (T : Prices) (S : Sheet) : Prop := ∀ i, i < S.count → verifyRow S T i = true

def middle (T : Prices) (i j : ℕ) : Limits :=
  ⟨T.cost i (mate j),368640-T.cost j (mate i)⟩

def chart (S : Sheet) (T : Prices) (i j k : ℕ) : Chart :=
  let x := bounds S i j 0
  let y := bounds S j k 0
  let z := middle T k i
  ⟨(S.label i).w,(S.label j).w,(S.label k).w,close x y z,close y z x,close z x y⟩

noncomputable section
variable {S : Sheet} {T : Prices} {i j k : ℕ} {q t u : Square}

private theorem ordered (h : Band q t 4)
    (hq : Normalized q) (ht : Normalized t) (hd : ∀ p, q.inside p → ¬ t.inside p)
    (hp : Uses S i q) (hs : Uses S j (mirror t)) (hv : S.Valid)
    (hf : T.Valid S) (ij : i ≤ j) :
    (T.cost i j : ℝ)*turnUnit ≤ t.θ-q.θ := by
  have hc := each_sound (hf i hp.bound) j hs.bound
  simp only [verifyPair,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at hc
  have hc := hc.resolve_left (not_lt.mpr ij)
  have hh := join_sound h hq ht hp.cell hs.cell P256.valid P256.rebate_ok P256.arms_ok
    (hv.label _ hp.bound) (hv.label _ hs.bound) rfl (by decide) (by decide) (by decide)
    (by decide) hc.1
  rw [Prices.cost,min_eq_left ij,max_eq_right ij]
  exact TurnJump.test_sound hc.2 hp.cell (fits_reflect hs.cell) hd (by linarith only [hh])

theorem cost_lower (h : Band q t 4)
    (hq : Normalized q) (ht : Normalized t) (hd : ∀ p, q.inside p → ¬ t.inside p)
    (hp : Uses S i q) (hs : Uses S j (mirror t)) (hv : S.Valid)
    (hf : T.Valid S) : (T.cost i j : ℝ)*turnUnit ≤ t.θ-q.θ := by
  rcases le_total i j with ij|ij
  · exact ordered h hq ht hd hp hs hv hf ij
  have hr : Uses S i (mirror (mirror q)) := by rwa [mirror_mirror]
  have hc := ordered h.reflect (norm_mirror ht) (norm_mirror hq)
    (sep_mirror (fun p ha hb => hd p hb ha)) hs hr hv hf ij
  rw [show T.cost i j = T.cost j i by rw [Prices.cost,Prices.cost,min_comm i j,max_comm i j]]
  simp only [mirror] at hc
  linarith only [hc]

theorem enclosed {O : Fin 8 → Square} {s : ℝ}
    (h : ThreeCore q t u O s 2 2 4) (hs : s ≤ R^2) (hv : S.Valid) (hf : T.Valid S)
    (hi : Located S i q) (hj : Located S j t) (hk : Located S k u) :
    (chart S T i j k).Contains q t u := by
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
  have a := Mesh.cost_lower (z:=0) (h.qtBand hs) qn tn qt hi.direct hj.reflected hv (by decide) rfl
  have b := Mesh.cost_lower (z:=0) (h.tuBand hs) tn un tu hj.direct hk.reflected hv (by decide) rfl
  have c := cost_lower (h.uqBand hs) un (qn.jump 1) uq hk.direct (hi.lift 1).reflected hv hf
  have d := Mesh.cost_lower (z:=3) (h.tqBand hs) tn (qn.jump 1) tq hj.direct
    (hi.lift 1).reflected hv (by decide) rfl
  have e := Mesh.cost_lower (z:=3) (h.utBand hs) un (tn.jump 1) ut hk.direct
    (hj.lift 1).reflected hv (by decide) rfl
  have f := cost_lower (h.quBand hs) qn un qu hi.direct hk.reflected hv hf
  simp only [jump,Int.cast_one,one_mul] at c d e
  have x : (bounds S i j 0).holds (t.θ-q.θ) :=
    ⟨a,by norm_num [bounds]; linarith only [circle,d]⟩
  have y : (bounds S j k 0).holds (u.θ-t.θ) :=
    ⟨b,by norm_num [bounds]; linarith only [circle,e]⟩
  have z : (middle T k i).holds (q.θ+2*π-u.θ) :=
    ⟨c,by norm_num [middle]; linarith only [circle,f]⟩
  exact ⟨hi.direct.cell,hj.direct.cell,hk.direct.cell,close_ok x y z (by ring),
    close_ok y z x (by ring),close_ok z x y (by ring)⟩

def Listed (S : Sheet) (T : Prices) (q t u : Square) : Prop :=
  ∃ i j k, i < S.count ∧ j < S.count ∧ k < S.count ∧
    (chart S T i j k).possible = true ∧ (chart S T i j k).Contains q t u

theorem frontier {z : Tree} {O : Fin 8 → Square} {s : ℝ}
    (h : ThreeCore q t u O s 2 2 4) (hs : s ≤ R^2) (hv : S.Valid) (hf : T.Valid S)
    (hc : verify S z initial = true) : Listed S T q t u := by
  obtain ⟨hq,ht,hu⟩ := h.bounds hs
  obtain ⟨i,hi⟩ := covers hc hq
  obtain ⟨j,hj⟩ := covers hc ht
  obtain ⟨k,hk⟩ := covers hc hu
  have ht := enclosed h hs hv hf hi hj hk
  exact ⟨i,j,k,hi.direct.bound,hj.direct.bound,hk.direct.bound,Chart.live ht,ht⟩

end
end ElevenPilot.Mesh.Four
