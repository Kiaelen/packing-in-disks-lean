module
public import TurnSingle
@[expose] public section

/-!
# Continuing the price bound through two more outer squares

A lane specifies a direction at the middle separator and a distance
from it. Four scalar transitions fit into one rectangle test, with the
same sine correction as the three-step ledger. A height can be dropped
only if the two complementary partial costs already exceed the budget.
-/
namespace ElevenPilot.Pressure.Rim
open Real Twelve StarterPanel Ledger
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

def source (v : Arch) (s k : Bool) : ℤ :=
  if s then (if k then v.b else v.a) else (if k then v.d else v.c)

def output (v : Arch) (s k : Bool) : ℤ :=
  if s then (if k then v.f else v.e) else (if k then v.h else v.g)

def prev (D T : Ledger) (i : ℕ) (s k : Bool) : ℤ :=
  if k then output (T.leaf i) s false else (D.leaf i).g

def back (D : Ledger) (i : ℕ) (k : Bool) : ℤ :=
  let v := D.leaf (D.frame.rev i)
  if k then v.f else v.g

def link (D T : Ledger) (i : ℕ) (s k : Bool) : Bool :=
  let v := D.leaf i
  let a := prev D T i s k
  let b := (D.hint i).plus+(D.hint i).minus
  decide (source (T.leaf i) s k ≤ a+b ∨
    167840 < a+back D i k+b ∨ k=false ∧ 0<(if s then v.neg else v.lo))

def glue (D T : Ledger) (i : ℕ) : Bool :=
  let x := D.leaf i
  let y := T.leaf i
  decide (x.lo=y.lo ∧ x.neg=y.neg) &&
  link D T i true false && link D T i true true &&
  link D T i false false && link D T i false true

def valid (D T : Ledger) : Bool :=
  decide (T.depth=D.depth) && each D.n (glue D T) && each (2*T.n-1) (fun i => T.checkTree (i+1))

theorem lane_bound (v u : Arch) (s k : Bool) :
    v.p+u.q+(output u s k-source v s k) ≤ v.bound u := by
  unfold Arch.bound
  apply add_le_add le_rfl
  cases s <;> cases k <;> simp only [output,source,Bool.false_eq_true,↓reduceIte] <;> omega

noncomputable section
variable {D T : Ledger} {i j l r d : ℕ} {s k : Bool} {t w a b z : ℝ} {o : Square}

structure In (v : Arch) (s k : Bool) (t r : ℝ) : Prop where
  low : level v.lo ≤ t
  neg : level v.neg ≤ -t
  bound : tick (source v s k) ≤ r + phase R t

structure Out (v : Arch) (s k : Bool) (t : ℝ) : Prop where
  low : level v.lo ≤ t
  neg : level v.neg ≤ -t

theorem In.raise {v u : Arch} (h : In v s k t z) (he : u.wrap v=true) : In u s k t z := by
  rw [Arch.wrap,decide_eq_true_eq] at he
  refine ⟨(level_mono he.1).trans h.low,(level_mono he.2.1).trans h.neg,
    le_trans (tick_mono ?_) h.bound⟩
  cases s <;> cases k <;> simp only [source,Bool.false_eq_true,↓reduceIte] <;> tauto

theorem Out.raise {v u : Arch} (h : Out v s k t) (he : u.wrap v=true) :
    Out u s k t ∧ output v s k ≤ output u s k := by
  rw [Arch.wrap,decide_eq_true_eq] at he
  refine ⟨⟨(level_mono he.1).trans h.low,(level_mono he.2.1).trans h.neg⟩,?_⟩
  cases s <;> cases k <;> simp only [output,Bool.false_eq_true,↓reduceIte] <;> tauto

theorem local_step {v u : Arch} (hx : In v s k t z) (hy : Out u s k w)
    (cv : v.check=true) (cu : u.check=true) (ct : v.test u=true)
    (ho : Normalized o) (oo : ¬Inner o) (hf : o.far ≤ R^2)
    (hi : Incoming o a t) (he : Outgoing o b w) :
    tick (output u s k)+phase R (-w) ≤ z+(b-a) := by
  simp only [Arch.check,Bool.and_eq_true,decide_eq_true_eq] at cv cu
  have h₁ : TurnBound R (level v.lo) (level u.neg) (tick (v.bound u)) :=
    TurnBound.weaken (checkTurn_sound ct) le_rfl le_rfl (tick_mono (le_max_right _ _))
  have low (j : ℤ) (h : -115700000 ≤ j) : -1157/1000 ≤ level j := by
    have hh := Int.cast_le (R:=ℝ) |>.mpr h
    push_cast at hh
    unfold level
    linarith only [hh]
  have h₂ := TurnBound.apply (TurnBound.raise h₁ (by norm_num [R]) (by norm_num [R])
    (low _ cv.1.1.1) (low _ cu.1.1.2) hx.low hy.neg) ho oo hf hi he le_rfl le_rfl
  have h₃ := Rebate.up_ok cv.1.2
  have h₄ := Rebate.up_ok cu.2
  have h₅ := tick_mono (lane_bound v u s k)
  have h₆ := hx.bound
  unfold tick level at *
  push_cast at h₅
  linarith only [h₂,h₃,h₄,h₅,h₆]

theorem shape_node (hv : valid D T=true) (hi : 0 < i) (hi' : i < 2*T.n) :
    (T.get i).check=true ∧ (T.n ≤ i ∨
       ((T.get i).wrap (T.get (2*i))=true ∧ (T.get i).wrap (T.get (2*i+1))=true)) := by
  rw [valid,Bool.and_eq_true] at hv
  have h := each_sound hv.2 (i-1) (by omega)
  simpa only [Nat.sub_add_cancel hi,Ledger.checkTree,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] using h

theorem transfer_in (hv : valid D T=true) (hi : 0 < i) (hd : Descend d i j)
    (hj : j < 2*T.n) (h : In (T.get j) s k t z) :
    i ≤ j ∧ In (T.get i) s k t z := by
  induction d generalizing i with
  | zero => rw [Descend] at hd; exact hd.symm ▸ And.intro le_rfl h
  | succ d ih =>
    rw [Descend] at hd
    rcases hd with a|a
    · obtain ⟨h₁,h₂⟩ := ih (by omega : 0 < 2*i) a
      have v := (shape_node hv hi (by omega)).2.resolve_left (by omega)
      exact ⟨by omega,h₂.raise v.1⟩
    · obtain ⟨h₁,h₂⟩ := ih (by omega : 0 < 2*i+1) a
      have v := (shape_node hv hi (by omega)).2.resolve_left (by omega)
      exact ⟨by omega,h₂.raise v.2⟩

theorem transfer_out (hv : valid D T=true) (hi : 0 < i) (hd : Descend d i j)
    (hj : j < 2*T.n) (h : Out (T.get j) s k t) :
    i ≤ j ∧ Out (T.get i) s k t ∧ output (T.get j) s k ≤ output (T.get i) s k := by
  induction d generalizing i with
  | zero => rw [Descend] at hd; exact hd.symm ▸ And.intro le_rfl ⟨h,le_rfl⟩
  | succ d ih =>
    rw [Descend] at hd
    rcases hd with a|a
    · obtain ⟨h₁,h₂,h₃⟩ := ih (by omega : 0 < 2*i) a
      have v := (shape_node hv hi (by omega)).2.resolve_left (by omega)
      obtain ⟨e,f⟩ := h₂.raise v.1
      exact ⟨by omega,e,h₃.trans f⟩
    · obtain ⟨h₁,h₂,h₃⟩ := ih (by omega : 0 < 2*i+1) a
      have v := (shape_node hv hi (by omega)).2.resolve_left (by omega)
      obtain ⟨e,f⟩ := h₂.raise v.2
      exact ⟨by omega,e,h₃.trans f⟩

theorem verified_step (hv : valid D T=true)
    (ho : Normalized o) (oo : ¬Inner o) (hf : o.far ≤ R^2)
    (h₁ : Incoming o a t) (h₂ : Outgoing o b w)
    (hx : In (T.get l) s k t z) (hy : Out (T.get r) s k w)
    (hl : l < 2*T.n) (hr : r < 2*T.n)
    (h : T.Cleared d i j) (hi : 0 < i) (hj : 0 < j)
    (ha : Descend d i l) (hb : Descend d j r) :
    tick (output (T.get r) s k)+phase R (-w) ≤ z+(b-a) := by
  induction h with
  | ok h =>
    obtain ⟨e,v⟩ := transfer_in hv hi ha hl hx
    obtain ⟨f,u,g⟩ := transfer_out hv hj hb hr hy
    exact (add_le_add_left (tick_mono g) _).trans (local_step v u
      (shape_node hv hi (e.trans_lt hl)).1 (shape_node hv hj (f.trans_lt hr)).1 h ho oo hf h₁ h₂)
  | split _ _ _ _ ac ad bc bd =>
    rw [Descend] at ha hb
    rcases ha with a|b <;> rcases hb with c|d
    · exact ac (by omega) (by omega) a c
    · exact ad (by omega) (by omega) a d
    · exact bc (by omega) (by omega) b c
    · exact bd (by omega) (by omega) b d

end
end ElevenPilot.Pressure.Rim
