module
public import PulseRail
@[expose] public section

/-! ## Evaluating the potentials on a covered height -/
namespace ElevenPilot.Badge.Pulse.Rail
open Real Twelve Pressure Pressure.Ledger StarterPanel
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def base : Terms := ⟨100400,70400,22500,167940⟩
def tilt : Terms := ⟨80400,70400,6500,0⟩

structure Cue where
  usual : ℕ
  special : ℕ
  other : ℕ
  up : ℤ
  down : ℤ

def fee (x : Box) (lane : ℕ) (p : Terms) (j k : ℕ) : Bool :=
  let a := Packed.read x.entry lane
  decide (50000000 ≤ x.neg) ||
    (tangent p.slope a x.lo x.neg j && tangent p.other (a+p.bump) x.lo x.neg k)

def track (x : Box) (b c : ℕ) (j : ℤ) : Prop :=
  Packed.read x.entry c + Packed.read x.exit b ≤ j

instance (x : Box) (b c : ℕ) (j : ℤ) : Decidable (track x b c j) := by
  unfold track
  infer_instance

def blendAt (x : Box) (k : ℤ) (lane : ℕ) (j : ℤ) : Prop :=
  Packed.read x.entry lane ≤ max (-Packed.read x.exit 0) (k-92160-Packed.read x.exit 2)+j

instance (x : Box) (k : ℤ) (lane : ℕ) (j : ℤ) : Decidable (blendAt x k lane j) := by
  unfold blendAt
  infer_instance

def stage (n : ℕ) (code : ℕ → ℤ) (x : Box) (h : Cue) : Bool :=
  let z := max 0 (max x.lo x.neg)
  let j := h.up+h.down
  fee x 0 base h.usual h.other &&
  fee x 3 tilt h.special h.other &&
  Rebate.down z h.up && Rebate.down (-z) h.down &&
  decide (track x 0 1 j ∧ track x 1 2 j ∧ track x 3 4 j) &&
  each n fun i => decide (blendAt x (code i) (5+2*i) j ∧ track x (5+2*i) (6+2*i) j)

def rows (D : Rail) (n : ℕ) (code : ℕ → ℤ) (h : ℕ → Cue) : Bool :=
  decide (5+2*n ≤ D.count) &&
    each D.size (fun i => stage n code (D.leaf i) (h i))

noncomputable section
open scoped Classical

variable {D : Rail} {t w a b : ℝ} {o : Square} {i j m n : ℕ} {p : Terms}
    {code : ℕ → ℤ} {h : ℕ → Cue}

def pick (D : Rail) (t : ℝ) := if hv : ∃ i, D.panel.Fits t i then Classical.choose hv else 0

def weight (D : Rail) (m : ℕ) : Cost := fun t =>
  phase R (-t) - tick (Packed.read (D.leaf (D.pick t)).exit m)

theorem picked (hv : D.verify = true) (ht : |t| ≤ 1157/1000) :
    D.panel.Fits t (D.pick t) := by
  rw [verify,Bool.and_eq_true] at hv
  have hh := Panel.cover hv.1 ht
  unfold pick
  rw [dite_eq_left hh]
  exact hh.choose_spec

theorem enclosure (hv : D.verify = true) (ht : D.panel.Fits t i) (m : ℕ) :
    Encloses (D.get (D.size+i)) t (Packed.read (D.leaf i).entry m)
      (Packed.read (D.leaf i).exit m) m := by
  exact ⟨ht.2.1,by rw [show (D.get (D.size+i)).neg=D.panel.lower (D.panel.rev i)
    from polarity hv ht.1];exact ht.2.2,le_rfl,le_rfl⟩

theorem gain (hv : D.verify = true) (hc : D.Clear D.depth 1 1)
    (hm : m < D.count) (ho : Normalized o) (oo : ¬Inner o) (hf : o.far ≤ R^2)
    (hi : Incoming o a t) (he : Outgoing o b w) (ht : |t| ≤ 1157/1000)
    (hw : |w| ≤ 1157/1000) :
    D.weight m w + phase R t ≤ b-a + tick (Packed.read (D.leaf (D.pick t)).entry m) := by
  have h₁ := picked hv ht
  have h₂ := picked hv hw
  have hl : D.pick t < D.size := h₁.1
  have hr : D.pick w < D.size := h₂.1
  have h₃ := hc.step hv hm ho oo hf hi he (enclosure hv h₁ m) (enclosure hv h₂ m)
    (by omega) (by omega) (by decide) (by decide)
    (descend D.depth 1 _ (by rw [one_mul]; exact Nat.le_add_right _ _)
      (by change D.size+D.pick t < 2*D.size;omega))
    (descend D.depth 1 _ (by rw [one_mul]; exact Nat.le_add_right _ _)
      (by change D.size+D.pick w < 2*D.size;omega))
  unfold weight
  linarith only [h₃]

theorem rate_fee {x : Box} {u v : ℕ}
    (hs : fee x m p u v = true) (hl : level x.lo ≤ t) (hw : level x.neg ≤ -t)
    (ht : |t| ≤ 1157/1000) (h₀ : -1/2 < t) :
    tick (Packed.read x.entry m) ≤ -price p t + phase R t :=
  fees_sound (v:=⟨x.lo,x.neg,0,0,Packed.read x.entry m,0,0,0,0,0,0,0⟩)
    (h:=⟨u,v,0,0⟩) hs hl hw ht h₀

theorem start (hv : D.verify = true) (hc : D.Clear D.depth 1 1)
    (hm : m < D.count) {u v : ℕ → ℕ}
    (hs : ∀ i, i < D.size → fee (D.leaf i) m p (u i) (v i) = true) :
    Start (price p) (D.weight m) := by
  intro o a t b w ho oo hf hi he h₀ h₁ hw
  have ht : |t| ≤ 1157/1000 := abs_le.mpr ⟨by linarith only [h₀],h₁⟩
  have h₃ := picked hv ht
  have hx := enclosure hv h₃ m
  have hz := rate_fee (hs _ h₃.1) hx.lo hx.neg ht h₀
  linarith only [hz,gain hv hc hm ho oo hf hi he ht hw]

theorem allowance (hv : D.verify = true) (ht : |t| ≤ 1157/1000)
    (hi : D.panel.Fits t i)
    (hu : Rebate.down (max 0 (max (D.leaf i).lo (D.leaf i).neg)) (h i).up = true)
    (hd : Rebate.down (-(max 0 (max (D.leaf i).lo (D.leaf i).neg))) (h i).down = true) :
    tick ((h i).up+(h i).down) ≤ phase R t+phase R (-t) := by
  let x := D.leaf i
  let z := max 0 (max x.lo x.neg)
  have a : tick (h i).up ≤ phase R (level z) := Rebate.down_ok hu
  have b : tick (h i).down ≤ phase R (-level z) := by
    have h₀ := Rebate.down_ok hd
    rwa [Int.cast_neg,neg_div] at h₀
  rw [show tick ((h i).up+(h i).down)=tick (h i).up+tick (h i).down by simp [tick,add_mul]]
  apply (add_le_add a b).trans
  have he : level z = max 0 (max (level x.lo) (level x.neg)) := by
    unfold level z
    push_cast
    rw [←max_div_div_right (by positivity),←max_div_div_right (by positivity),zero_div]
  rw [he]
  exact jointPhase_min (by norm_num [R]) ht (enclosure hv hi 0).lo (enclosure hv hi 0).neg

theorem progress (hv : D.verify = true) (hc : D.Clear D.depth 1 1)
    (hm : m < D.count)
    (hd : ∀ i, i < D.size → track (D.leaf i) j m ((h i).up+(h i).down))
    (ha : ∀ t, |t| ≤ 1157/1000 →
      tick ((h (D.pick t)).up+(h (D.pick t)).down) ≤ phase R t+phase R (-t)) :
    Turn (D.weight j) (D.weight m) := by
  intro o a t b w ho oo hf hi he ht hw
  have h₁ := tick_mono (hd _ (picked hv ht).1)
  rw [show ∀ i j : ℤ, tick (i+j) = tick i + tick j by intro i j;simp [tick,add_mul]] at h₁
  have h₂ := gain hv hc hm ho oo hf hi he ht hw
  unfold weight at *
  linarith only [h₁,ha t ht,h₂]

theorem join_progress {k : ℤ} (hv : D.verify = true) (hc : D.Clear D.depth 1 1)
    (hm : m < D.count)
    (hd : ∀ i, i < D.size → blendAt (D.leaf i) k m ((h i).up+(h i).down))
    (ha : ∀ t, |t| ≤ 1157/1000 →
      tick ((h (D.pick t)).up+(h (D.pick t)).down) ≤ phase R t+phase R (-t)) :
    Turn (join (D.weight 0) (D.weight 2) (tick k)) (D.weight m) := by
  intro o a t b w ho oo hf hi he ht hw
  have h₁ := tick_mono (hd _ (picked hv ht).1)
  have h₂ := gain hv hc hm ho oo hf hi he ht hw
  have h₃ := ha t ht
  have h₄ : tick 92160 = π/2 := by norm_num [tick,turnUnit];ring
  rcases max_choice (-Packed.read (D.leaf (D.pick t)).exit 0)
      (k-92160-Packed.read (D.leaf (D.pick t)).exit 2) with hx|hx
  · rw [hx] at h₁
    apply le_trans _ (add_le_add_left (le_max_left _ _) _)
    unfold weight tick at *
    push_cast at h₁ h₃
    linarith only [h₁,h₂,h₃]
  · rw [hx] at h₁
    apply le_trans _ (add_le_add_left (le_max_right _ _) _)
    unfold weight tick at *
    push_cast at h₁ h₃ h₄
    linarith only [h₁,h₂,h₃,h₄]

structure Ready (D : Rail) (n : ℕ) (code : ℕ → ℤ) (h : ℕ → Cue) : Prop where
  verify : D.verify = true
  clear : D.Clear D.depth 1 1
  rows : D.rows n code h = true

namespace Ready

theorem count (v : D.Ready n code h) : 5+2*n ≤ D.count := by
  have hv := v.rows
  rw [Rail.rows,Bool.and_eq_true,decide_eq_true_eq] at hv
  exact hv.1

theorem leaf (v : D.Ready n code h) (i : ℕ) (hi : i < D.size) :
    let x := D.leaf i
    let j := (h i).up+(h i).down
    let z := max 0 (max x.lo x.neg)
    fee x 0 base (h i).usual (h i).other = true ∧
    fee x 3 tilt (h i).special (h i).other = true ∧
    Rebate.down z (h i).up = true ∧ Rebate.down (-z) (h i).down = true ∧
    track x 0 1 j ∧ track x 1 2 j ∧ track x 3 4 j ∧
    ∀ k, k < n → blendAt x (code k) (5+2*k) j ∧ track x (5+2*k) (6+2*k) j := by
  have hv := v.rows
  rw [Rail.rows,Bool.and_eq_true] at hv
  have a := each_sound hv.2 i hi
  simp only [stage,Bool.and_eq_true,decide_eq_true_eq] at a
  obtain ⟨⟨⟨⟨⟨p,q⟩,r⟩,s⟩,u,w,y⟩,z⟩ := a
  exact ⟨p,q,r,s,u,w,y,fun k hk => of_decide_eq_true (each_sound z k hk)⟩

theorem credit (v : D.Ready n code h) (t : ℝ) (ht : |t| ≤ 1157/1000) :
    tick ((h (D.pick t)).up+(h (D.pick t)).down) ≤ phase R t+phase R (-t) := by
  have fi := picked v.verify ht
  obtain ⟨_,_,a,b,_⟩ := v.leaf _ fi.1
  exact allowance v.verify ht fi a b

def standard (v : D.Ready n code h) : Prefix fare where
  one := D.weight 0
  two := D.weight 1
  first := start (p:=base) v.verify v.clear (by have := v.count;omega)
    (u:=fun i => (h i).usual) (v:=fun i => (h i).other) (fun i hi => (v.leaf i hi).1)
  second := progress v.verify v.clear (by have := v.count;omega)
    (fun i hi => (v.leaf i hi).2.2.2.2.1) v.credit

def special (v : D.Ready n code h) : Prefix (price tilt) where
  one := D.weight 3
  two := D.weight 4
  first := start v.verify v.clear (by have := v.count;omega)
    (u:=fun i => (h i).special) (v:=fun i => (h i).other) (fun i hi => (v.leaf i hi).2.1)
  second := progress v.verify v.clear (by have := v.count;omega)
    (fun i hi => (v.leaf i hi).2.2.2.2.2.2.1) v.credit

def main (v : D.Ready n code h) (k : ℕ) (hk : k < n) : Sweep (tick (code k)) where
  toPrefix := v.standard
  three := D.weight 2
  four := D.weight (5+2*k)
  five := D.weight (6+2*k)
  third := progress (j:=0+1) v.verify v.clear (by have := v.count;omega)
    (fun i hi => (v.leaf i hi).2.2.2.2.2.1) v.credit
  fourth := join_progress v.verify v.clear (by have := v.count;omega)
    (fun i hi => ((v.leaf i hi).2.2.2.2.2.2.2 k hk).1) v.credit
  fifth := progress v.verify v.clear (by have := v.count;omega)
    (fun i hi => ((v.leaf i hi).2.2.2.2.2.2.2 k hk).2) v.credit

end Ready
end
end ElevenPilot.Badge.Pulse.Rail
