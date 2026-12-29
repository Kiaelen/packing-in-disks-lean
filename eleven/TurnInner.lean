module
public import TurnRoofData
@[expose] public section

/-! ## Consequences for all three inner centers -/
namespace ElevenPilot
open Real ElevenOuter Twelve Twelve.Three
noncomputable section
set_option maxHeartbeats 1300000

theorem Narrow11.height {q : Square} (h : Narrow11 q) (hq : Normalized q) :
    |q.b| < 11/20 := by linarith only [h.2,hq.folded]

theorem Narrow11.radius {q : Square} (h : Narrow11 q) (hq : Normalized q) :
    d2 q < 629/1000 := by
  have h₁ := h.1
  have h₂ := h.2
  unfold d2
  rcases le_total q.a (11/20) with he|he
  · nlinarith only [he,hq.large,h.height hq,sq_abs q.b,abs_nonneg q.b]
  · have hb : |q.b| < 11/10-q.a := by linarith
    have hs := pow_le_pow_left₀ (abs_nonneg q.b) hb.le 2
    nlinarith only [hs,sq_abs q.b,he,h₁]

private theorem tax_bound {q : Square} (h : Narrow11 q) (hq : Normalized q) (c s : ℝ)
    (hc : |c| ≤ 1) (hs : |s| ≤ 1) :
    |c*q.a|+|s*q.b| < (|c|+|s|)/2+15701/100000 := by
  rw [abs_mul,abs_mul,abs_of_pos hq.large]
  rcases le_total (1/2) |q.b| with he|he
  · have ha : 0 ≤ q.a-1/2 := sub_nonneg.mpr (he.trans hq.folded)
    linarith only [h.2,mul_le_of_le_one_left ha hc,
      mul_le_of_le_one_left (sub_nonneg.mpr he) hs]
  · have ha : q.a-1/2 < 15701/100000 := by linarith only [h.1]
    have hu : |c| * (q.a-1/2) < 15701/100000 := by
      rcases le_total 0 (q.a-1/2) with hl|hl
      · exact (mul_le_of_le_one_left hl hc).trans_lt ha
      · exact (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg c) hl).trans_lt (by norm_num)
    linarith only [hu,mul_le_mul_of_nonneg_left he (abs_nonneg s)]

theorem inner_min {q t : Square} (nq : Normalized q) (nt : Normalized t)
    (ht : Narrow11 t) (hd : ∀ p, q.inside p → ¬t.inside p) : 34299/100000 < q.a := by
  by_contra! h
  let a := t.θ-q.θ
  let c := cos a
  let s := sin a
  have hc : |c| ≤ 1 := abs_cos_le_one a
  have hs : |s| ≤ 1 := abs_sin_le_one a
  have h₁ := tax_bound ht nt c s hc hs
  have h₂ := tax_bound ht nt s c hs hc
  have ha : |q.a| ≤ 34299/100000 := by rwa [abs_of_pos nq.large]
  have hb := nq.folded.trans h
  have hlow : 1 ≤ |c|+|s| := tax_min a
  have hhigh : |t.a| < 65701/100000 := by rw [abs_of_pos nt.large]; exact ht.1
  have hhigh' := nt.folded.trans_lt ht.1
  have e := sat hd
  change (1+|c|+|s|)/2 ≤ |c*t.a-s*t.b-q.a| ∨ (1+|c|+|s|)/2 ≤ |s*t.a+c*t.b-q.b| ∨
    (1+|c|+|s|)/2 ≤ |t.a-c*q.a-s*q.b| ∨ (1+|c|+|s|)/2 ≤ |t.b+s*q.a-c*q.b| at e
  rcases e with e|e|e|e
  · linarith only [e,ha,h₁,abs_sub (c*t.a-s*t.b) q.a,abs_sub (c*t.a) (s*t.b)]
  · linarith only [e,hb,h₂,abs_sub (s*t.a+c*t.b) q.b,abs_add_le (s*t.a) (c*t.b)]
  · have z := add_le_add (mul_le_mul_of_nonneg_left ha (abs_nonneg c))
      (mul_le_mul_of_nonneg_left hb (abs_nonneg s))
    rw [←abs_mul,←abs_mul] at z
    linarith only [e,hhigh,hlow,z,abs_sub (t.a-c*q.a) (s*q.b),abs_sub t.a (c*q.a)]
  · have z := add_le_add (mul_le_mul_of_nonneg_left ha (abs_nonneg s))
      (mul_le_mul_of_nonneg_left hb (abs_nonneg c))
    rw [←abs_mul,←abs_mul] at z
    linarith only [e,hhigh',hlow,z,abs_sub (t.b+s*q.a) (c*q.b),abs_add_le t.b (s*q.a)]

structure InnerBounds (q : Square) : Prop where
  low : 34299/100000 < q.a
  high : q.a < 65701/100000
  folded : |q.b| ≤ q.a
  height : |q.b| < 11/20
  norm : d2 q < 629/1000
  roof : q.a+|q.b| < 11/10

theorem ThreeCore.bounds {q t u : Square} {O : Fin 8 → Square} {s : ℝ} {a b c : ℕ}
    (h : ThreeCore q t u O s a b c) (hs : s ≤ StarterPanel.R^2) :
    InnerBounds q ∧ InnerBounds t ∧ InnerBounds u := by
  obtain ⟨nq,nt,nu⟩ := h.narrow11 hs
  have hq := h.cycle.1.left
  have ht := h.cycle.1.right
  have hu := h.cycle.2.1.right
  have z (v w : Square) (hv : Normalized v) (hw : Normalized w)
      (nv : Narrow11 v) (nw : Narrow11 w) (hd : ∀ p, v.inside p → ¬w.inside p) :
      InnerBounds v :=
    ⟨inner_min hv hw nw hd,nv.1,hv.folded,nv.height hv,nv.radius hv,nv.2⟩
  exact ⟨z q t hq ht nq nt h.cycle.1.separated,
    z t u ht hu nt nu h.cycle.2.1.separated,
    z u t hu ht nu nt (fun p hp ht => h.cycle.2.1.separated p ht hp)⟩

end
end ElevenPilot
