module
public import PressureGrid
@[expose] public section

/-! ## Adaptive subdivision of the two-dimensional height domain -/
namespace ElevenPilot.Pressure.Ledger
open Twelve StarterPanel
set_option maxHeartbeats 1800000
set_option maxRecDepth 2048

def sweep (D : Ledger) : ℕ → ℕ → ℕ → Bool
  | 0, i, j => (D.get i).test (D.get j)
  | d+1, i, j =>
    (D.get i).test (D.get j) ||
      (sweep D d (2*i) (2*j) && sweep D d (2*i) (2*j+1) &&
       sweep D d (2*i+1) (2*j) && sweep D d (2*i+1) (2*j+1))

inductive Cleared (D : Ledger) : ℕ → ℕ → ℕ → Prop
  | ok {d i j} (h : (D.get i).test (D.get j) = true) : Cleared D d i j
  | split {d i j} (a : Cleared D d (2*i) (2*j)) (b : Cleared D d (2*i) (2*j+1))
      (c : Cleared D d (2*i+1) (2*j)) (e : Cleared D d (2*i+1) (2*j+1)) :
      Cleared D (d+1) i j

def Descend : ℕ → ℕ → ℕ → Prop
  | 0, i, j => i=j
  | d+1, i, j => Descend d (2*i) j ∨ Descend d (2*i+1) j

variable {D : Ledger} {i j d l r : ℕ}

theorem descend (d i j : ℕ) (hl : i*2^d ≤ j) (hr : j < (i+1)*2^d) :
    Descend d i j := by
  induction d generalizing i with
  | zero => simp only [pow_zero,mul_one] at hl hr; rw [Descend]; omega
  | succ d ih =>
    rw [Descend]
    rcases lt_or_ge j ((2*i+1)*2^d) with h|h
    · exact .inl (ih _ (by rw [show 2*i*2^d=i*2^(d+1) by ring]; exact hl) h)
    · exact .inr (ih _ h (by rw [show (2*i+1+1)*2^d=(i+1)*2^(d+1) by ring]; exact hr))

theorem from_root (h : i < D.n) : Descend D.depth 1 (D.n+i) :=
  descend _ _ _ (by rw [one_mul]; exact Nat.le_add_right _ _)
    (by change D.n+i < 2*D.n; omega)

theorem sweep_sound (h : D.sweep d i j = true) : D.Cleared d i j := by
  induction d generalizing i j with
  | zero => rw [sweep] at h; exact .ok h
  | succ d ih =>
    simp only [sweep,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with p|⟨⟨⟨p,q⟩,r⟩,s⟩
    · exact .ok p
    · exact .split (ih p) (ih q) (ih r) (ih s)

noncomputable section

theorem check_node (hv : D.verify = true) (hi : 0 < i) (hi' : i < 2*D.n) :
    (D.get i).check = true ∧ (D.n ≤ i ∨
       ((D.get i).wrap (D.get (2*i)) = true ∧ (D.get i).wrap (D.get (2*i+1)) = true)) := by
  rw [verify,Bool.and_eq_true] at hv
  have h := each_sound hv.2 (i-1) (by omega)
  simpa only [Nat.sub_add_cancel hi,checkTree,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] using h

theorem transfer (hv : D.verify = true) (hi : 0 < i) (hd : Descend d i j)
    (hj : j < 2*D.n)
    {t : ℝ} {x : Rates} (h : (D.get j).Contains (price D.terms) t x) :
    i ≤ j ∧ (D.get i).Contains (price D.terms) t x := by
  induction d generalizing i with
  | zero =>
    rw [Descend] at hd
    exact hd.symm ▸ And.intro le_rfl h
  | succ d ih =>
    rw [Descend] at hd
    rcases hd with a|b
    · obtain ⟨h1,h2⟩ := ih (by omega : 0 < 2*i) a
      have v := (check_node hv hi (by omega)).2.resolve_left (by omega)
      exact ⟨by omega,h2.raise v.1⟩
    · obtain ⟨h1,h2⟩ := ih (by omega : 0 < 2*i+1) b
      have v := (check_node hv hi (by omega)).2.resolve_left (by omega)
      exact ⟨by omega,h2.raise v.2⟩

theorem Cleared.step (hv : D.verify = true)
    {t w a b : ℝ} {x y : Rates} {o : Square}
    (ho : Normalized o) (oo : ¬Inner o) (hf : o.far ≤ R^2)
    (h₁ : Incoming o a t) (h₂ : Outgoing o b w)
    (hx : (D.get l).Contains (price D.terms) t x)
    (hy : (D.get r).Contains (price D.terms) w y)
    (hl : l < 2*D.n) (hr : r < 2*D.n)
    (h : D.Cleared d i j) (hi : 0 < i) (hj : 0 < j)
    (ha : Descend d i l) (hb : Descend d j r) :
    Step (price D.terms) t a b x y := by
  induction h with
  | ok h =>
    obtain ⟨e,v⟩ := transfer hv hi ha hl hx
    obtain ⟨f,u⟩ := transfer hv hj hb hr hy
    exact transition v u (check_node hv hi (e.trans_lt hl)).1
      (check_node hv hj (f.trans_lt hr)).1 h ho oo hf h₁ h₂
  | split _ _ _ _ ac ad bc bd =>
    rw [Descend] at ha hb
    rcases ha with a|b <;> rcases hb with c|d
    · exact ac (by omega) (by omega) a c
    · exact ad (by omega) (by omega) a d
    · exact bc (by omega) (by omega) b c
    · exact bd (by omega) (by omega) b d

def scheme (hv : D.verify = true) (h : D.Cleared D.depth 1 1) :
    Scheme (price D.terms) (tick D.terms.target) where
  active t x := ∃ i, i < D.n ∧ (D.leaf i).Contains (price D.terms) t x
  cover t ht := by
    have h₀ := hv
    rw [verify,Bool.and_eq_true,Bool.and_eq_true] at h₀
    obtain ⟨i,fi⟩ := Panel.cover h₀.1.1 ht
    have a := leaf_sound (each_sound h₀.1.2 i fi.1) ht fi
    have b := leaf_sound (each_sound h₀.1.2 _ fi.flip.1) (by rwa [abs_neg]) fi.flip
    exact ⟨_,_,⟨i,fi.1,a.1⟩,⟨_,fi.flip.1,b.1⟩,a.2⟩
  step ho oo hf h₁ h₂ hx hy := by
    obtain ⟨i,hi,hx⟩ := hx
    obtain ⟨j,hj,hy⟩ := hy
    exact h.step hv ho oo hf h₁ h₂ hx hy (by omega) (by omega) (by decide) (by decide)
      (from_root hi) (from_root hj)

end
end ElevenPilot.Pressure.Ledger
