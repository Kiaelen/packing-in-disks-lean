module
public import TurnPrice
public import TurnInner
public import ElevenJump
@[expose] public section

/-!
# An angular compatibility table for the three inner squares

Labels of consecutive squares are paired after reflecting the second
label. Reversing a band therefore just exchanges the two table
indices. Every entry starts with a min-plus lower bound, then removes
an initial subinterval by the separating-axis test.
-/
namespace ElevenPilot.Mesh
open Real Twelve Twelve.Three StarterPanel GapPrice
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

/-- The four directed band lengths are 2, 3, 5 and 6. -/
def left (z : ℕ) := if z < 2 then 1 else if z = 2 then 2 else 3
def right (z : ℕ) := if z = 0 then 1 else if z = 1 then 2 else 3

structure Label where
  w : Cell
  p : Profile

structure Row where
  raw : ℕ
  lower : ℕ

structure Sheet where
  count : ℕ
  label : ℕ → Label
  row : ℕ → Row

def slot (j z : ℕ) : ℕ := 4*j+z

def verifyCost (P : Panel) (L M : Label) (r : Row) (j z : ℕ) : Bool :=
  let l := Packed.read r.raw (slot j z)
  let u := Packed.read r.lower (slot j z)
  join P (left z) (right z) L.p M.p l &&
  TurnJump.test L.w (reflect M.w) l u

def Sheet.verifyLabel (S : Sheet) (P : Panel) (E : Rebate) (m i : ℕ) : Bool :=
  build P E m 3 (S.label i).w (S.label i).p

def Sheet.verifyPair (S : Sheet) (P : Panel) (i j : ℕ) : Bool :=
  decide (j < i) ||
    each 4 (fun z => verifyCost P (S.label i) (S.label j) (S.row i) j z)

def Sheet.verifyRow (S : Sheet) (P : Panel) (i : ℕ) : Bool :=
  each S.count (S.verifyPair P i)

def Sheet.cost (S : Sheet) (i j z : ℕ) : ℤ :=
  Packed.read (S.row (min i j)).lower (slot (max i j) z)

theorem Sheet.symm (S : Sheet) (i j z : ℕ) : S.cost i j z = S.cost j i z := by
  rw [Sheet.cost,Sheet.cost,min_comm i j,max_comm i j]

noncomputable section

structure Sheet.Valid (S : Sheet) : Prop where
  label : ∀ i, i < S.count → S.verifyLabel P256.table P256.rebate P256.angles i = true
  row : ∀ i, i < S.count → S.verifyRow P256.table i = true

structure Uses (S : Sheet) (i : ℕ) (q : Square) : Prop where
  bound : i < S.count
  cell : Fits (S.label i).w q

variable {q t : Square} {S : Sheet} {i j z n : ℕ}

theorem mirror_mirror (q : Square) : mirror (mirror q) = q := by simp [mirror]

theorem fits_reflect {v : Cell} (h : Fits v (mirror q)) : Fits (reflect v) q := by
  simpa only [mirror_mirror] using fits_mirror h

private theorem increasing (h : Band q t n)
    (hq : Normalized q) (ht : Normalized t) (hd : ∀ p, q.inside p → ¬ t.inside p)
    (hp : Uses S i q) (hs : Uses S j (mirror t)) (hv : S.Valid)
    (ij : i ≤ j) (hz : z < 4) (hn : left z + right z = n) :
    (S.cost i j z:ℝ)*turnUnit ≤ t.θ-q.θ := by
  have hc := each_sound (hv.row i hp.bound) j hs.bound
  rw [Sheet.verifyPair,Bool.or_eq_true,decide_eq_true_eq] at hc
  have hc := each_sound (hc.resolve_left (not_lt.mpr ij)) z hz
  simp only [verifyCost,Bool.and_eq_true] at hc
  have hk : 1 ≤ left z ∧ left z ≤ 3 := by unfold left; split_ifs <;> omega
  have hj : 1 ≤ right z ∧ right z ≤ 3 := by unfold right; split_ifs <;> omega
  have ht' := join_sound h hq ht hp.cell hs.cell P256.valid P256.rebate_ok P256.arms_ok
    (hv.label _ hp.bound) (hv.label _ hs.bound) hn hk.1 hj.1 hk.2 hj.2 hc.1
  rw [Sheet.cost,min_eq_left ij,max_eq_right ij]
  exact TurnJump.test_sound hc.2 hp.cell (fits_reflect hs.cell) hd (by linarith only [ht'])

theorem cost_lower (h : Band q t n)
    (hq : Normalized q) (ht : Normalized t) (hd : ∀ p, q.inside p → ¬ t.inside p)
    (hp : Uses S i q) (hs : Uses S j (mirror t)) (hv : S.Valid)
    (hz : z < 4) (hn : left z + right z = n) :
    (S.cost i j z:ℝ)*turnUnit ≤ t.θ-q.θ := by
  rcases le_total i j with ij|ij
  · exact increasing h hq ht hd hp hs hv ij hz hn
  have hr : Uses S i (mirror (mirror q)) := by rwa [mirror_mirror]
  have hc := increasing h.reflect (norm_mirror ht) (norm_mirror hq)
    (sep_mirror (fun p ha hb => hd p hb ha)) hs hr hv ij hz hn
  rw [S.symm i j]
  simp only [mirror] at hc
  linarith only [hc]

end
end ElevenPilot.Mesh
