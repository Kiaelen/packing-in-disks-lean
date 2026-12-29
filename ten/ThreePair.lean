module

public import ThreeBoxes

@[expose] public section
/-! # Excluding a prefix of the relative orientations of two narrow squares -/
namespace Twelve.Three
open Real
noncomputable section

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

def clearSector (w v : Cell) (k : ℕ) : Bool :=
  clearForm (v.c-50000) (-v.b-50000) (50000+w.a) k &&
  clearForm (-v.a-50000) (v.d-50000) (50000-w.c) k &&
  clearForm (v.d-50000) (v.c-50000) (50000+w.b) k &&
  clearForm (-v.b-50000) (-v.a-50000) (50000-w.d) k &&
  clearForm (-w.a-50000) (-w.b-50000) (50000-v.c) k &&
  clearForm (w.c-50000) (w.d-50000) (50000+v.a) k &&
  clearForm (-w.b-50000) (w.c-50000) (50000-v.d) k &&
  clearForm (w.d-50000) (-w.a-50000) (50000+v.b) k

theorem clearSector_lt {w v : Cell} {q r : Square} {k : ℕ}
    (hk : k ≤ 2880) (h : clearSector w v k = true)
    (hq : Fits w q) (hr : Fits v r) (ho : q.θ ≤ r.θ)
    (hd : ∀ p, q.inside p → ¬r.inside p) : q.θ + k*unit < r.θ := by
  by_contra! hh
  have ht : 0 ≤ r.θ-q.θ := sub_nonneg.mpr ho
  have hu : r.θ-q.θ ≤ k*unit := by linarith
  have hm : r.θ-q.θ ≤ π/2 := hu.trans (angle_limit hk)
  have hc : 0 ≤ cos (r.θ-q.θ) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],hm⟩
  have hs : 0 ≤ sin (r.θ-q.θ) := sin_nonneg_of_nonneg_of_le_pi ht (by linarith [pi_pos])
  have e := sat hd
  simp only [abs_of_nonneg hc,abs_of_nonneg hs,le_abs] at e
  simp only [clearSector,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩ := h
  rcases e with (e|e)|(e|e)|(e|e)|(e|e)
  · have f := clearForm_lt hk ht hu h1
    push_cast at f
    linarith only [e,f,hq.1,mul_le_mul_of_nonneg_right hr.2.2.1 hc,
      mul_le_mul_of_nonneg_right hr.2.1 hs]
  · have f := clearForm_lt hk ht hu h2
    push_cast at f
    linarith only [e,f,hq.2.2.1,mul_le_mul_of_nonneg_right hr.1 hc,
      mul_le_mul_of_nonneg_right hr.2.2.2 hs]
  · have f := clearForm_lt hk ht hu h3
    push_cast at f
    linarith only [e,f,hq.2.1,mul_le_mul_of_nonneg_right hr.2.2.2 hc,
      mul_le_mul_of_nonneg_right hr.2.2.1 hs]
  · have f := clearForm_lt hk ht hu h4
    push_cast at f
    linarith only [e,f,hq.2.2.2,mul_le_mul_of_nonneg_right hr.2.1 hc,
      mul_le_mul_of_nonneg_right hr.1 hs]
  · have f := clearForm_lt hk ht hu h5
    push_cast at f
    linarith only [e,f,hr.2.2.1,mul_le_mul_of_nonneg_right hq.1 hc,
      mul_le_mul_of_nonneg_right hq.2.1 hs]
  · have f := clearForm_lt hk ht hu h6
    push_cast at f
    linarith only [e,f,hr.1,mul_le_mul_of_nonneg_right hq.2.2.1 hc,
      mul_le_mul_of_nonneg_right hq.2.2.2 hs]
  · have f := clearForm_lt hk ht hu h7
    push_cast at f
    linarith only [e,f,hr.2.2.2,mul_le_mul_of_nonneg_right hq.2.1 hc,
      mul_le_mul_of_nonneg_right hq.2.2.1 hs]
  · have f := clearForm_lt hk ht hu h8
    push_cast at f
    linarith only [e,f,hr.2.1,mul_le_mul_of_nonneg_right hq.2.2.2 hc,
      mul_le_mul_of_nonneg_right hq.1 hs]

/-- Search at most one complete turn. -/
def clearEdge (w v : Cell) (k : ℕ) : Bool :=
  if k = 0 then true
  else if k ≤ 2880 then clearSector w v k
  else clearSector w v 2880 && (if k ≤ 5760 then clearSector w v.turn (k-2880)
  else clearSector w v.turn 2880 && (if k ≤ 8640 then clearSector w v.turn.turn (k-5760)
  else clearSector w v.turn.turn 2880 && (if k ≤ 11520 then
    clearSector w v.turn.turn.turn (k-8640) else false)))

private theorem advanceTurn {w v : Cell} {q r : Square}
    (h : clearSector w v 2880 = true)
    (hq : Fits w q) (hr : Fits v r) (ho : q.θ ≤ r.θ)
    (hd : ∀ p, q.inside p → ¬r.inside p) :
    q.θ ≤ (turn r).θ ∧ (∀ p, q.inside p → ¬(turn r).inside p) := by
  have e := clearSector_lt le_rfl h hq hr ho hd
  push_cast at e
  exact ⟨by simp only [turn];linarith only [e, angle_unit],
    fun p hp hr => hd p hp ((turn_inside r p).mp hr)⟩

theorem clearEdge_le {w v : Cell} {q r : Square} {k : ℕ}
    (h : clearEdge w v k = true)
    (hq : Fits w q) (hr : Fits v r) (ho : q.θ ≤ r.θ)
    (hd : ∀ p, q.inside p → ¬r.inside p) : k*unit ≤ r.θ-q.θ := by
  unfold clearEdge at h
  split at h
  · next h0 => simp [h0,sub_nonneg.mpr ho]
  split at h
  · next h1 => linarith only [clearSector_lt h1 h hq hr ho hd]
  rename_i hn1
  rw [Bool.and_eq_true] at h
  obtain ⟨ho',hd'⟩ := advanceTurn h.1 hq hr ho hd
  replace h := h.2
  split at h
  · next h2 =>
      have e := clearSector_lt (by omega) h hq hr.turn ho' hd'
      rw [Nat.cast_sub (by omega)] at e
      simp only [turn] at e
      push_cast at e
      linarith only [e,angle_unit]
  rename_i hn2
  rw [Bool.and_eq_true] at h
  obtain ⟨ho'',hd''⟩ := advanceTurn h.1 hq hr.turn ho' hd'
  replace h := h.2
  split at h
  · next h3 =>
      have e := clearSector_lt (by omega) h hq hr.turn.turn ho'' hd''
      rw [Nat.cast_sub (by omega)] at e
      simp only [turn] at e
      push_cast at e
      linarith only [e,angle_unit]
  rename_i hn3
  rw [Bool.and_eq_true] at h
  obtain ⟨ho₄,hd₄⟩ := advanceTurn h.1 hq hr.turn.turn ho'' hd''
  replace h := h.2
  split at h
  · next h4 =>
      have e := clearSector_lt (by omega) h hq hr.turn.turn.turn ho₄ hd₄
      rw [Nat.cast_sub (by omega)] at e
      simp only [turn] at e
      push_cast at e
      linarith only [e,angle_unit]
  · contradiction

end
end Twelve.Three
