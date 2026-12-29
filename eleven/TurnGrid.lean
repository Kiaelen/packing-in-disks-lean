module
public import TurnCheck
public import ElevenBand
@[expose] public section

/-! Rows are certified in blocks. Checking one triangle and confirming
the packed entries agree under reversal suffices by reflection. -/
namespace ElevenPilot.Panel
open StarterPanel

def triangle (P : Panel) (j : ℕ) : Bool :=
  each P.n fun i =>
    if i ≤ j then checkTurn (P.lower i) (P.lower j) (Packed.read (P.row j) i)
    else decide (Packed.read (P.row i) j = Packed.read (P.row j) i)

def block (P : Panel) (b j : ℕ) : Bool :=
  each b fun i => P.triangle (j*b+i)

theorem triangle_sound {P : Panel} (h : ∀ j, j < P.n → P.triangle j = true)
    (hc : P.coherent = true) : P.Valid R := by
  have z {i j : ℕ} (hi : i < P.n) (hj : j < P.n) (hij : i ≤ j) :
      checkTurn (P.lower i) (P.lower j) (Packed.read (P.row j) i) = true := by
    have e := each_sound (h j hj) i hi
    rwa [ite_eq_left hij] at e
  refine ⟨hc,?_⟩
  intro i j hi hj x y a g hxy hn hr ha hg ht hw
  rcases le_or_gt i j with he|he
  · exact checkTurn_sound (z hi hj he) hxy hn hr ha hg ht hw
  · have e := each_sound (h j hj) i hi
    rw [ite_eq_right he.not_ge,decide_eq_true_eq] at e
    rw [← e]
    exact TurnBound.swap (checkTurn_sound (z hj hi he.le)) hxy hn hr ha hg ht hw

theorem blocks_sound {P : Panel} {n b : ℕ} (hb : 0 < b)
    (hn : P.n ≤ n*b) (hc : P.coherent = true)
    (h : ∀ j, j < n → P.block b j = true) : P.Valid R := by
  refine triangle_sound ?_ hc
  intro j hj
  have hk := (Nat.div_lt_iff_lt_mul hb).mpr (hj.trans_le hn)
  have he := each_sound (h _ hk) _ (Nat.mod_lt j hb)
  rwa [Nat.div_add_mod'] at he

end ElevenPilot.Panel
