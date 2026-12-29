module
public import PulseShadow
@[expose] public section

/-!
# Local arithmetic at a fixed pivot

The transfer from the longer arrival gives an upper bound on L,
which bounds A from above when B is bounded below. The tilted
tariff can then improve that same bound. A finite list of trial
indices specifies the order in which to apply the implications.
-/
namespace ElevenPilot.Badge.Pulse
open Real Twelve Twelve.Three Pressure
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

structure Bill where
  n : ℕ
  code : ℕ → ℤ
  front : ℕ
  rear : ℕ

namespace Bill

def normal (b : Bill) := -Packed.read b.front 0
def tilted (b : Bill) := -Packed.read b.front 1
def quote (b : Bill) (i : ℕ) := -Packed.read b.rear (i+2)

def charge (z U : ℤ) := 30000-(251*z-250*U)/1255
def lower (b : Bill) (z U : ℤ) :=
  if 50000 ≤ z then max b.normal (b.tilted-charge z U) else b.normal

def update (b : Bill) (z U : ℤ) (i : ℕ) : ℤ :=
  let t := 16480 + b.quote i + b.lower z U
  if i < b.n ∧ 0 < t then min U (b.code i-t) else U

def ceiling (b : Bill) (z : ℤ) : ℕ → ℕ → ℤ
  | 0, _ => 10040
  | d+1, w => b.update z (b.ceiling z d (w >>> 5)) (w &&& 31)

def accepts (b : Bill) (z : ℤ) (d w i : ℕ) (x y : ℤ) : Bool :=
  let U := b.ceiling z d w
  let g := b.quote i+8240
  decide (i < b.n ∧ x+b.code i ≤ g ∧ y+U ≤ g)

noncomputable section

variable {q t u : Square} {a c : Bool} {b : Bill} {h : Ridge q t u a c}
    {z U x y : ℤ} {d w i : ℕ}

structure Valid (b : Bill) (h : Ridge q t u a c) : Prop where
  standard : tick b.normal+rate+L h-π/2 ≤ W h
  special : 1/2 ≤ B h → tick b.tilted+rate+L h-π/2-tick 20000*(A h+1/2) ≤ W h
  incoming : ∀ i, i < b.n → W h+tick (b.quote i)+rate-π/2 ≤ max (tick (b.code i)) (L h-F h)

theorem Valid.lower (v : b.Valid h) (hb : (z:ℝ) ≤ 100000*B h) (hu : L h ≤ tick U) :
    tick (b.lower z U)+rate+L h-π/2 ≤ W h := by
  unfold Bill.lower
  split
  · next hz =>
    have hb' : 1/2 ≤ B h := by
      have ht : (50000:ℝ) ≤ z := by exact_mod_cast hz
      linarith only [ht,hb]
    rcases max_choice b.normal (b.tilted-charge z U) with he|he
    · rw [he];exact v.standard
    rw [he]
    have h₀ : 30000*1255 - (251*z-250*U) ≤ 1255*charge z U := by
      unfold charge
      omega
    have h₁ : (30000:ℝ)*1255-(251*z-250*U) ≤ 1255*charge z U := by exact_mod_cast h₀
    have h₂ : L h = rate*(A h+B h-1) := rfl
    have h₃ := v.special hb'
    unfold rate at h₂ h₃ ⊢
    unfold tick at h₂ h₃ hu ⊢
    push_cast at h₂ h₃ ⊢
    linarith only [h₂,h₃,hu,mul_le_mul_of_nonneg_right hb turnUnit_pos.le,
      mul_le_mul_of_nonneg_right h₁ turnUnit_pos.le]
  · exact v.standard

theorem Valid.improve (v : b.Valid h) (hb : (z:ℝ) ≤ 100000*B h)
    (hu : L h ≤ tick U) (i : ℕ) : L h ≤ tick (b.update z U i) := by
  unfold update
  dsimp only
  split
  · next he =>
    have h₀ := v.lower hb hu
    have h₁ := v.incoming i he.1
    have h₂ : (0:ℝ) < 16480+b.quote i+b.lower z U := by exact_mod_cast he.2
    have h₃ := mul_pos h₂ turnUnit_pos
    have h₄ : 184320*turnUnit=π := by unfold turnUnit;ring
    have h₅ := excess_nonneg h
    have hh : L h ≤ tick (b.code i-(16480+b.quote i+b.lower z U)) := by
      rcases max_choice (tick (b.code i)) (L h-F h) with hh|hh <;>
        rw [hh] at h₁ <;> unfold rate at h₀ h₁ <;> unfold tick at h₀ h₁ ⊢ <;>
        push_cast at h₀ h₁ ⊢ <;> linarith only [h₀,h₁,h₃,h₄,h₅]
    rcases min_choice U (b.code i-(16480+b.quote i+b.lower z U)) with hh'|hh' <;>
      rw [hh'] <;> assumption
  · exact hu

theorem Valid.cap (v : b.Valid h) (hb : (z:ℝ) ≤ 100000*B h) (d w : ℕ) :
    L h ≤ tick (b.ceiling z d w) := by
  induction d generalizing w with
  | zero => exact Pulse.cap h
  | succ d ih =>
    rw [ceiling]
    exact v.improve hb (ih _) _

theorem Valid.bound (v : b.Valid h) (hb : (z:ℝ) ≤ 100000*B h)
    (ht : b.accepts z d w i x y = true) :
    W h ≤ -tick x ∨ W h + F h ≤ -tick y := by
  simp only [accepts,decide_eq_true_eq] at ht
  have h₀ := v.cap hb d w
  have h₁ := v.incoming i ht.1
  have h₂ := tick_mono ht.2.1
  have h₃ := tick_mono ht.2.2
  have h₄ : 184320*turnUnit=π := by unfold turnUnit;ring
  rcases max_choice (tick (b.code i)) (L h-F h) with he|he
  · left;rw [he] at h₁
    unfold rate at h₁
    unfold tick at h₁ h₂ ⊢
    push_cast at h₁ h₂
    linarith only [h₁,h₂,h₄]
  · right;rw [he] at h₁
    unfold rate at h₁
    unfold tick at h₀ h₁ h₃ ⊢
    push_cast at h₁ h₃
    linarith only [h₀,h₁,h₃,h₄]

theorem Valid.simple (v : b.Valid h) (hb : (z:ℝ) ≤ 100000*B h)
    (ht : b.accepts z d w i x x = true) : W h ≤ -tick x := by
  rcases v.bound hb ht with hx|hx
  · exact hx
  · linarith only [hx,excess_nonneg h]

end
end Bill
end ElevenPilot.Badge.Pulse
