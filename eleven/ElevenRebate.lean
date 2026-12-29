module
public import ElevenCredit
public import ElevenTrig
public import ElevenSeed
@[expose] public section

/-! ## Integer certificates for the gain at an interior separator -/
namespace ElevenPilot
open Real StarterPanel

structure Rebate where
  top : ℕ
  plus : ℕ
  minus : ℕ
  gain : ℕ

namespace Rebate

def signedSin (k : ℤ) : ℤ := if k<0 then -turnSin (-k).toNat else turnSin k.toNat
def down (t k : ℤ) := decide (-92160 ≤ k ∧ k ≤ 92160 ∧
  221386685*(signedSin k+10) ≤ (100000000+t)*10000000000)
def up (t k : ℤ) := decide (-92160 ≤ k ∧ k ≤ 92160 ∧
  (100000000+t)*10000000000 ≤ 221386685*(signedSin k-10))

def verify (E : Rebate) (P : Panel) : Bool :=
  each P.n fun i =>
    let t := P.lower i
    let w := P.lower (P.rev i)
    let z := max 0 (max t w)
    up t (Packed.read E.top i) &&
    down z (Packed.read E.plus i) &&
    down (-z) (Packed.read E.minus i) &&
    decide (-115700000 ≤ t ∧ Packed.read E.gain i ≤ Packed.read E.plus i +
      Packed.read E.minus i - Packed.read E.top i - Packed.read E.top (P.rev i))

noncomputable section

private theorem signed_ok {k : ℤ} (hl : -92160 ≤ k) (hu : k ≤ 92160) :
    |(signedSin k:ℝ)-10^10*sin (k*turnUnit)| ≤ 10 := by
  unfold signedSin
  split
  · next hk =>
      have hh := turnSin_ok (show (-k).toNat ≤ 184320 by omega)
      rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega : 0 ≤ -k),Int.cast_neg,neg_mul,sin_neg] at hh
      rw [Int.cast_neg,← abs_neg]
      convert hh using 2
      ring
  · next hk =>
      have hh := turnSin_ok (show k.toNat ≤ 184320 by omega)
      rwa [← Int.cast_natCast,Int.toNat_of_nonneg (by omega : 0 ≤ k)] at hh

private theorem arcsin_tick {k : ℤ} (hl : -92160 ≤ k) (hu : k ≤ 92160) :
    arcsin (sin ((k:ℝ)*turnUnit)) = (k:ℝ)*turnUnit := by
  have h₁ : (-92160:ℝ) ≤ k := by exact_mod_cast hl
  have h₂ : (k:ℝ) ≤ 92160 := by exact_mod_cast hu
  apply arcsin_sin <;> unfold turnUnit <;>
    linarith only [mul_le_mul_of_nonneg_right h₁ pi_pos.le,mul_le_mul_of_nonneg_right h₂ pi_pos.le]

theorem down_ok {t k : ℤ} (h : down t k = true) :
    (k:ℝ)*turnUnit ≤ phase R (t/10^8) := by
  rw [down,decide_eq_true_eq] at h
  have hs := (abs_le.mp (signed_ok h.1 h.2.1)).1
  have ht := (Int.cast_le (R:=ℝ)).mpr h.2.2
  push_cast at ht
  rw [←arcsin_tick h.1 h.2.1]
  apply arcsin_le_arcsin
  unfold R
  linarith only [ht,hs]

theorem up_ok {t k : ℤ} (h : up t k = true) :
    phase R (t/10^8) ≤ (k:ℝ)*turnUnit := by
  rw [up,decide_eq_true_eq] at h
  have hs := (abs_le.mp (signed_ok h.1 h.2.1)).2
  have ht := (Int.cast_le (R:=ℝ)).mpr h.2.2
  push_cast at ht
  rw [←arcsin_tick h.1 h.2.1]
  apply arcsin_le_arcsin
  unfold R
  linarith only [ht,hs]

structure Valid (E : Rebate) (P : Panel) : Prop where
  lower : ∀ i, i < P.n → -1157/1000 ≤ P.level i
  credit : ∀ i h, P.Fits h i → |h| ≤ 1157/1000 →
    (Packed.read E.gain i:ℝ)*turnUnit ≤
      phase R h-phase R (P.level i)+(phase R (-h)-phase R (P.level (P.rev i)))

theorem verify_sound {E : Rebate} {P : Panel} (hv : E.verify P = true) : E.Valid P := by
  have test (i : ℕ) (hi : i < P.n) := each_sound hv i hi
  simp only [Bool.and_eq_true,decide_eq_true_eq] at test
  constructor
  · intro i hi
    have hh : (-115700000:ℝ) ≤ P.lower i := by exact_mod_cast (test i hi).2.1
    unfold Panel.level
    linarith only [hh]
  · intro i h hf hh
    obtain ⟨⟨⟨u,d⟩,e⟩,_,hc⟩ := test i hf.1
    have a := up_ok u
    have b := up_ok (test _ (Panel.rev_lt hf.1)).1.1.1
    have c := down_ok d
    have f := down_ok e
    let z := max 0 (max (P.level i) (P.level (P.rev i)))
    have he : (↑(max 0 (max (P.lower i) (P.lower (P.rev i)))):ℝ)/10^8=z := by
      unfold z Panel.level
      push_cast
      rw [←max_div_div_right (by positivity),←max_div_div_right (by positivity),zero_div]
    rw [he] at c
    rw [Int.cast_neg,neg_div,he] at f
    have h₁ := jointPhase_min (by norm_num [R] : 2213/1000 ≤ R) hh hf.2.1 hf.2.2
    change phase R z+phase R (-z) ≤ phase R h+phase R (-h) at h₁
    have h₂ := (Int.cast_le (R:=ℝ)).mpr hc
    push_cast at h₂
    change phase R (P.level i) ≤ _ at a
    change phase R (P.level (P.rev i)) ≤ _ at b
    linarith only [a,b,c,f,h₁,mul_le_mul_of_nonneg_right h₂ turnUnit_pos.le]

end
end Rebate
end ElevenPilot
