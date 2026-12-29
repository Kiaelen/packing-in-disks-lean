module
public import PulsePath
public import PulsePack
public import PressureTree
@[expose] public section

/-!
# Transfer of several height potentials by a single turn bound

Each lane of a node stores two lower bounds, an incoming value with
phase added and the negative of an outgoing value with phase removed.
A certified turn on a product of nodes can justify all lanes at once.
-/
namespace ElevenPilot.Badge.Pulse
open Real Twelve Pressure StarterPanel
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

structure Box where
  lo : ℤ
  neg : ℤ
  p : ℤ
  q : ℤ
  entry : ℕ
  exit : ℕ

def Box.check (x : Box) : Bool :=
  decide (-115700000 ≤ x.lo ∧ -115700000 ≤ x.neg) &&
    Rebate.up x.lo x.p && Rebate.up x.neg x.q

def Box.wrap (n : ℕ) (x y : Box) : Bool :=
  decide (x.lo ≤ y.lo ∧ x.neg ≤ y.neg) &&
    (Packed.dom n x.entry y.entry && Packed.dom n x.exit y.exit)

def Box.test (n : ℕ) (x y : Box) (d : ℤ) : Bool :=
  Packed.check n x.entry y.exit (x.p+y.q-d) &&
    checkTurn x.lo y.neg d

structure Rail where
  depth : ℕ
  count : ℕ
  get : ℕ → Box

namespace Rail

def size (D : Rail) := 2^D.depth
def panel (D : Rail) : Panel := ⟨D.size,fun i => (D.get (D.size+i)).lo,fun _ => 0⟩
def leaf (D : Rail) (i : ℕ) := D.get (D.size+i)

def checkNode (D : Rail) (i : ℕ) : Bool :=
  let x := D.get i
  x.check && (if D.size ≤ i then decide (x.neg = D.panel.lower (D.panel.rev (i-D.size)))
    else Box.wrap D.count x (D.get (2*i)) && Box.wrap D.count x (D.get (2*i+1)))

def verify (D : Rail) : Bool :=
  D.panel.coherent && each (2*D.size-1) (fun i => D.checkNode (i+1))

def sweep (D : Rail) (page : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,i,j,k => Box.test D.count (D.get i) (D.get j) ((page k:ℤ)-92160)
  | d+1,i,j,k =>
    let z := page k
    if z < 1000000 then Box.test D.count (D.get i) (D.get j) ((z:ℤ)-92160)
    else
      let t := z-1000000
      sweep D page d (2*i) (2*j) t && sweep D page d (2*i) (2*j+1) (t+1) &&
      sweep D page d (2*i+1) (2*j) (t+2) && sweep D page d (2*i+1) (2*j+1) (t+3)

inductive Clear (D : Rail) : ℕ → ℕ → ℕ → Prop
  | pass {d i j} (z : ℤ)
      (h : Box.test D.count (D.get i) (D.get j) z = true) : Clear D d i j
  | split {d i j} (a : Clear D d (2*i) (2*j)) (b : Clear D d (2*i) (2*j+1))
      (c : Clear D d (2*i+1) (2*j)) (e : Clear D d (2*i+1) (2*j+1)) :
      Clear D (d+1) i j

variable {D : Rail} {i j d l r k m : ℕ}

theorem sweep_sound (page : ℕ → ℕ) (h : D.sweep page d i j k = true) :
    D.Clear d i j := by
  induction d generalizing i j k with
  | zero => rw [sweep] at h;exact .pass _ h
  | succ d ih =>
    rw [sweep] at h
    dsimp only at h
    split at h
    · exact .pass _ h
    · simp only [Bool.and_eq_true] at h
      exact .split (ih h.1.1.1) (ih h.1.1.2) (ih h.1.2) (ih h.2)

theorem node (v : D.verify = true) (hi : 0 < i) (hi' : i < 2*D.size) :
    D.checkNode i = true := by
  rw [verify,Bool.and_eq_true] at v
  simpa only [Nat.sub_add_cancel hi] using each_sound v.2 (i-1) (by omega)

theorem grow (v : D.verify = true) (hi : 0 < i) (hi' : i < D.size) :
    Box.wrap D.count (D.get i) (D.get (2*i)) = true ∧
    Box.wrap D.count (D.get i) (D.get (2*i+1)) = true := by
  have h := node v hi (by omega)
  simp only [checkNode,ite_eq_right (not_le.mpr hi'),Bool.and_eq_true] at h
  exact h.2

theorem good (v : D.verify = true) (hi : 0 < i) (hi' : i < 2*D.size) :
    (D.get i).check = true := by
  have hv := node v hi hi'
  simp only [checkNode,Bool.and_eq_true] at hv
  exact hv.1

theorem polarity (v : D.verify = true) (hi : i < D.size) :
    (D.leaf i).neg = D.panel.lower (D.panel.rev i) := by
  have hv := node v (i:=D.size+i) (by omega) (by omega)
  simp only [checkNode,ite_eq_left (Nat.le_add_right D.size i),
    Nat.add_sub_cancel_left,Bool.and_eq_true,decide_eq_true_eq] at hv
  exact hv.2

noncomputable section
open Ledger

structure Encloses (x : Box) (t : ℝ) (u v : ℤ) (lane : ℕ) : Prop where
  lo : level x.lo ≤ t
  neg : level x.neg ≤ -t
  enter : Packed.read x.entry lane ≤ u
  exit : Packed.read x.exit lane ≤ v

variable {t w a b : ℝ} {u v z y : ℤ} {o : Square}

theorem Encloses.raise {x q : Box}
    (h : Encloses q t u v m) (hk : Box.wrap D.count x q = true) (hm : m < D.count) :
    Encloses x t u v m := by
  rw [Box.wrap,Bool.and_eq_true,decide_eq_true_eq] at hk
  rw [Bool.and_eq_true] at hk
  have ht := And.intro (Packed.dom_sound hk.2.1 m hm) (Packed.dom_sound hk.2.2 m hm)
  exact ⟨(level_mono hk.1.1).trans h.lo,(level_mono hk.1.2).trans h.neg,
    ht.1.trans h.enter,ht.2.trans h.exit⟩

theorem transfer (hv : D.verify = true) (hi : 0 < i) (hd : Descend d i j)
    (hj : j < 2*D.size) (hm : m < D.count)
    (h : Encloses (D.get j) t u v m) :
    i ≤ j ∧ Encloses (D.get i) t u v m := by
  induction d generalizing i with
  | zero =>
    rw [Descend] at hd
    exact hd.symm ▸ And.intro le_rfl h
  | succ d ih =>
    rw [Descend] at hd
    rcases hd with a|b
    · obtain ⟨h1,h2⟩ := ih (by omega : 0 < 2*i) a
      exact ⟨by omega,h2.raise (grow hv hi (by omega)).1 hm⟩
    · obtain ⟨h1,h2⟩ := ih (by omega : 0 < 2*i+1) b
      exact ⟨by omega,h2.raise (grow hv hi (by omega)).2 hm⟩

private theorem floor_height {t : ℤ} (h : -115700000 ≤ t) : -1157/1000 ≤ level t := by
  have h₁ : (-115700000:ℝ) ≤ t := by exact_mod_cast h
  unfold level
  linarith only [h₁]

theorem box_step {x q : Box} {p : ℤ} (hx : Encloses x t u v m) (hy : Encloses q w z y m)
    (cx : x.check = true) (cq : q.check = true)
    (ht : Box.test D.count x q p = true) (hm : m < D.count)
    (ho : Normalized o) (oo : ¬Inner o) (hf : o.far ≤ R^2)
    (hi : Incoming o a t) (he : Outgoing o b w) :
    phase R t + phase R (-w) ≤ b-a+tick u+tick y := by
  rw [Box.test,Bool.and_eq_true] at ht
  simp only [Box.check,Bool.and_eq_true,decide_eq_true_eq] at cx cq
  have h₁ : TurnBound R (level x.lo) (level q.neg) (tick p) := checkTurn_sound ht.2
  have h₂ := TurnBound.apply (TurnBound.raise h₁ (by norm_num [R]) (by norm_num [R])
    (floor_height cx.1.1.1) (floor_height cq.1.1.2) hx.lo hy.neg) ho oo hf hi he le_rfl le_rfl
  have h₃ := Rebate.up_ok cx.1.2
  have h₄ := Rebate.up_ok cq.2
  have h₅ := tick_mono ((Packed.check_sound ht.1 m hm).trans (add_le_add hx.enter hy.exit))
  unfold tick level at *
  push_cast at h₅
  linarith only [h₂,h₃,h₄,h₅]

theorem Clear.step (hv : D.verify = true) (hm : m < D.count)
    (ho : Normalized o) (oo : ¬Inner o) (hf : o.far ≤ R^2)
    (h₁ : Incoming o a t) (h₂ : Outgoing o b w)
    (hx : Encloses (D.get l) t u v m)
    (hy : Encloses (D.get r) w z y m)
    (hl : l < 2*D.size) (hr : r < 2*D.size)
    (h : D.Clear d i j) (hi : 0 < i) (hj : 0 < j)
    (ha : Descend d i l) (hb : Descend d j r) :
    phase R t + phase R (-w) ≤ b-a+tick u+tick y := by
  induction h with
  | pass p h =>
    obtain ⟨e,v⟩ := transfer hv hi ha hl hm hx
    obtain ⟨f,u⟩ := transfer hv hj hb hr hm hy
    exact box_step v u (good hv hi (e.trans_lt hl)) (good hv hj (f.trans_lt hr)) h hm ho oo hf h₁ h₂
  | split _ _ _ _ ac ad bc bd =>
    rw [Descend] at ha hb
    rcases ha with a|b <;> rcases hb with c|d
    · exact ac (by omega) (by omega) a c
    · exact ad (by omega) (by omega) a d
    · exact bc (by omega) (by omega) b c
    · exact bd (by omega) (by omega) b d

end
end Rail
end ElevenPilot.Badge.Pulse
