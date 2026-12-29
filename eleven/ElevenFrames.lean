module
public import ThreePair
public import ElevenArcData

@[expose] public section

/-!
# Relative-frame separation on arbitrary intervals

The common integer trigonometric grid has 32 steps per degree.
Negative relative angles are essential, since the center rays are ordered
while their edge frames need not be.
-/
namespace ElevenPilot
open Twelve Twelve.Three Real
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

def degrees (k : ℤ) := (k:ℝ)*unit

theorem degrees_add (k j : ℤ) : degrees (k+j) = degrees k + degrees j := by
  simp [degrees, add_mul]

theorem degrees_sub (k j : ℤ) : degrees (k-j) = degrees k - degrees j := by
  simp [degrees, sub_mul]

theorem degrees_neg (k : ℤ) : degrees (-k) = -degrees k := by simp [degrees]

theorem degrees_mono {k j : ℤ} (h : k ≤ j) : degrees k ≤ degrees j :=
  mul_le_mul_of_nonneg_right (Int.cast_le.mpr h) unit_pos.le

theorem degrees_nat (k : ℕ) : degrees k = k*unit := by simp [degrees]

lemma quarter : degrees 2880 = π/2 := by unfold degrees; push_cast; linarith only [angle_unit]
lemma minus_quarter : degrees (-2880) = -π/2 := by rw [degrees_neg,quarter]; ring
lemma half : degrees 5760 = π := by unfold degrees; push_cast; linarith only [angle_unit]
lemma eighth : degrees 1440 = π/4 := by unfold degrees; push_cast; linarith only [angle_unit]
lemma full : degrees 11520 = 2*π := by unfold degrees; push_cast; linarith only [angle_unit]
lemma zero_deg : degrees 0 = 0 := by simp [degrees]

def bandForm (x y z : ℤ) (l k : ℕ) : Bool :=
  clearForm x y z k || clearForm y x z (2880-l) ||
  decide ((x ≤ 0 ∨ y ≤ 0) ∧ highForm x y l < z*100000000 ∧ highForm x y k < z*100000000)

lemma bandForm_lt {x y z : ℤ} {l k : ℕ} {t : ℝ} (hk : k ≤ 2880)
    (hl : l ≤ 2880) (ht : l*unit ≤ t) (hu : t ≤ k*unit)
    (h : bandForm x y z l k = true) :
    (x:ℝ)*cos t+(y:ℝ)*sin t < (z:ℝ) := by
  have hz : 0 ≤ (l:ℝ)*unit := mul_nonneg (Nat.cast_nonneg _) unit_pos.le
  simp only [bandForm,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with (h|h)|⟨hs,h1,h2⟩
  · exact clearForm_lt hk (hz.trans ht) hu h
  · have h0 := angle_limit hk
    have h' : π/2-t ≤ ((2880-l:ℕ):ℝ)*unit := by
      rw [Nat.cast_sub hl]
      push_cast
      linarith only [angle_unit,ht]
    have hh := clearForm_lt (Nat.sub_le 2880 l) (show 0 ≤ π/2-t by linarith) h' h
    rwa [sin_pi_div_two_sub,cos_pi_div_two_sub,add_comm] at hh
  · have eval_at {j : ℕ} (hj : j ≤ 2880) (hh : highForm x y j < z*100000000) :
        (x:ℝ)*cos (j*unit)+(y:ℝ)*sin (j*unit) < (z:ℝ) := by
      have hu' := Int.cast_lt (R:=ℝ) |>.mpr hh
      push_cast at hu'
      linarith only [hu',le_highForm x y j hj]
    have hlo := eval_at hl h1
    have hhi := eval_at hk h2
    have hsg : 0 ≤ -(x:ℝ) ∨ 0 ≤ -(y:ℝ) :=
      hs.imp (fun h => neg_nonneg.mpr (Int.cast_nonpos.mpr h))
        (fun h => neg_nonneg.mpr (Int.cast_nonpos.mpr h))
    let f (a : ℝ) := -(x:ℝ)*cos a + -(y:ℝ)*sin a
    let b := min (f (l*unit)) (f (k*unit))
    have hbot : -(z:ℝ) < b := lt_min (by unfold f; linarith) (by unfold f; linarith)
    have hh := form_lower (x := -(x:ℝ)) (y := -(y:ℝ)) (z := b)
      ⟨hz,ht,hu,angle_limit hk⟩ (min_le_left _ _) (min_le_right _ _) hsg
    linarith only [hbot,hh]

def bandSector (w v : Cell) (l k : ℕ) : Bool :=
  bandForm (v.c-50000) (-v.b-50000) (50000+w.a) l k &&
  bandForm (-v.a-50000) (v.d-50000) (50000-w.c) l k &&
  bandForm (v.d-50000) (v.c-50000) (50000+w.b) l k &&
  bandForm (-v.b-50000) (-v.a-50000) (50000-w.d) l k &&
  bandForm (-w.a-50000) (-w.b-50000) (50000-v.c) l k &&
  bandForm (w.c-50000) (w.d-50000) (50000+v.a) l k &&
  bandForm (-w.b-50000) (w.c-50000) (50000-v.d) l k &&
  bandForm (w.d-50000) (-w.a-50000) (50000+v.b) l k

theorem bandSector_lt {w v : Cell} {q r : Square} {l k : ℕ}
    (hl : l ≤ 2880) (hk : k ≤ 2880) (h : bandSector w v l k = true)
    (hq : Fits w q) (hr : Fits v r) (ho : l*unit ≤ r.θ-q.θ)
    (hd : ∀ p, q.inside p → ¬r.inside p) : q.θ + k*unit < r.θ := by
  by_contra! hh
  have ht : 0 ≤ r.θ-q.θ := (mul_nonneg (Nat.cast_nonneg _) unit_pos.le).trans ho
  have hu : r.θ-q.θ ≤ k*unit := by linarith
  have hm : r.θ-q.θ ≤ π/2 := hu.trans (angle_limit hk)
  have hc : 0 ≤ cos (r.θ-q.θ) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],hm⟩
  have hs : 0 ≤ sin (r.θ-q.θ) := sin_nonneg_of_nonneg_of_le_pi ht (by linarith [pi_pos])
  have e := sat hd
  simp only [abs_of_nonneg hc,abs_of_nonneg hs,le_abs] at e
  simp only [bandSector,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩ := h
  rcases e with (e|e)|(e|e)|(e|e)|(e|e)
  · have f := bandForm_lt hk hl ho hu h1
    push_cast at f
    linarith only [e,f,hq.1,mul_le_mul_of_nonneg_right hr.2.2.1 hc,
      mul_le_mul_of_nonneg_right hr.2.1 hs]
  · have f := bandForm_lt hk hl ho hu h2
    push_cast at f
    linarith only [e,f,hq.2.2.1,mul_le_mul_of_nonneg_right hr.1 hc,
      mul_le_mul_of_nonneg_right hr.2.2.2 hs]
  · have f := bandForm_lt hk hl ho hu h3
    push_cast at f
    linarith only [e,f,hq.2.1,mul_le_mul_of_nonneg_right hr.2.2.2 hc,
      mul_le_mul_of_nonneg_right hr.2.2.1 hs]
  · have f := bandForm_lt hk hl ho hu h4
    push_cast at f
    linarith only [e,f,hq.2.2.2,mul_le_mul_of_nonneg_right hr.2.1 hc,
      mul_le_mul_of_nonneg_right hr.1 hs]
  · have f := bandForm_lt hk hl ho hu h5
    push_cast at f
    linarith only [e,f,hr.2.2.1,mul_le_mul_of_nonneg_right hq.1 hc,
      mul_le_mul_of_nonneg_right hq.2.1 hs]
  · have f := bandForm_lt hk hl ho hu h6
    push_cast at f
    linarith only [e,f,hr.1,mul_le_mul_of_nonneg_right hq.2.2.1 hc,
      mul_le_mul_of_nonneg_right hq.2.2.2 hs]
  · have f := bandForm_lt hk hl ho hu h7
    push_cast at f
    linarith only [e,f,hr.2.2.2,mul_le_mul_of_nonneg_right hq.2.1 hc,
      mul_le_mul_of_nonneg_right hq.2.2.1 hs]
  · have f := bandForm_lt hk hl ho hu h8
    push_cast at f
    linarith only [e,f,hr.2.1,mul_le_mul_of_nonneg_right hq.2.2.2 hc,
      mul_le_mul_of_nonneg_right hq.1 hs]



def intervalBand (w v : Cell) (l u : ℤ) : Bool :=
  decide (u < 0 ∨ 2880 < l) ||
    bandSector w v l.toNat (min 2880 u.toNat)

theorem intervalBand_elim {w v : Cell} {q o : Square} {l u : ℤ}
    (hb : intervalBand w v l u = true) (hq : Fits w q) (ho : Fits v o)
    (hd : ∀ p, q.inside p → ¬o.inside p)
    (hl : degrees l ≤ o.θ-q.θ) (hu : o.θ-q.θ ≤ degrees u)
    (h0 : 0 ≤ o.θ-q.θ) (h1 : o.θ-q.θ ≤ π/2) : False := by
  have hL : l ≤ 2880 := by
    by_contra! h
    have h' := mul_lt_mul_of_pos_right (Int.cast_lt (R:=ℝ) |>.mpr h) unit_pos
    have aux : degrees 2880 < degrees l := h'
    rw [quarter] at aux
    linarith
  have hU : 0 ≤ u := by
    by_contra! h
    have h' := mul_lt_mul_of_pos_right (Int.cast_lt (R:=ℝ) |>.mpr h) unit_pos
    have aux : degrees u < degrees 0 := h'
    rw [zero_deg] at aux
    linarith
  simp only [intervalBand,Bool.or_eq_true,decide_eq_true_eq] at hb
  have he := hb.resolve_left (by omega)
  have hlo : (l.toNat:ℝ)*unit ≤ o.θ-q.θ := by
    rcases le_total 0 l with h|h
    · rw [← degrees_nat,Int.toNat_of_nonneg h]
      exact hl
    · rw [Int.toNat_of_nonpos h,Nat.cast_zero,zero_mul]
      exact h0
  have hhi : o.θ-q.θ ≤ (↑(min 2880 u.toNat) : ℝ)*unit := by
    rcases le_total 2880 u.toNat with h|h
    · rw [min_eq_left h,← degrees_nat,show ((2880:ℕ):ℤ) = 2880 by rfl,quarter]
      exact h1
    · rw [min_eq_right h,← degrees_nat,Int.toNat_of_nonneg hU]
      exact hu
  have e := bandSector_lt (by omega) (min_le_left _ _) he hq ho hlo hd
  linarith only [e,hhi]

def frameBound (w v : Cell) (l u : ℤ) : Bool :=
  decide (u ≤ l) || (decide (-2880 ≤ l ∧ u ≤ 8640) &&
    intervalBand w.turn v (l+2880) (u+2880) &&
    intervalBand w v l u &&
    intervalBand w v.turn (l-2880) (u-2880) &&
    intervalBand w v.turn.turn (l-5760) (u-5760))

theorem frameBound_sound {w v : Cell} {q o : Square} {l u : ℤ}
    (hb : frameBound w v l u = true) (hq : Fits w q) (ho : Fits v o)
    (hd : ∀ p, q.inside p → ¬o.inside p)
    (hl : degrees l ≤ o.θ-q.θ) : degrees u ≤ o.θ-q.θ := by
  simp only [frameBound, Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hb
  rcases hb with h | ⟨⟨⟨⟨⟨h0,h1⟩,a⟩,b⟩,c⟩,d⟩
  · exact (degrees_mono h).trans hl
  by_contra! hu
  have hneg := degrees_mono h0
  rw [minus_quarter] at hneg
  have hpos := degrees_mono h1
  rw [show (8640:ℤ) = 2880+5760 from rfl,degrees_add,quarter,half] at hpos
  have hdq (p) (hp : (Three.turn q).inside p) := hd p ((turn_inside q p).mp hp)
  have hdo (p) (hp : q.inside p) (hr : (Three.turn o).inside p) :=
    hd p hp ((turn_inside o p).mp hr)
  have hdo' (p) (hp : q.inside p) (hr : (Three.turn (Three.turn o)).inside p) :=
    hdo p hp ((turn_inside (Three.turn o) p).mp hr)
  rcases le_total (o.θ-q.θ) 0 with ha|ha
  · apply intervalBand_elim a hq.turn ho hdq
    all_goals simp only [degrees_add,quarter,Three.turn]; linarith
  rcases le_total (o.θ-q.θ) (π/2) with hbs|hbs
  · exact intervalBand_elim b hq ho hd hl hu.le ha hbs
  rcases le_total (o.θ-q.θ) π with hc|hc
  · apply intervalBand_elim c hq ho.turn hdo
    all_goals simp only [degrees_sub,quarter,Three.turn]; linarith
  apply intervalBand_elim d hq ho.turn.turn hdo'
  all_goals simp only [degrees_sub,half,Three.turn]; linarith

end
end ElevenPilot
