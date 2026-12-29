module
public import ElevenTrig
public import ElevenFrames
@[expose] public section

/-! ## Separating axes at a resolution of 1/1024 degree

This refines the interval argument in ElevenFrames. The interval may
straddle a quadrant, be negative, or extend beyond a complete turn.
-/
namespace ElevenPilot.TurnJump
open Twelve Twelve.Three Real
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

def lc (k : ℕ) := if k=0 then (10000000000:ℤ) else turnCos k-10
def hc (k : ℕ) := if k=92160 then (0:ℤ) else turnCos k+10
def ls (k : ℕ) := if k=92160 then (10000000000:ℤ) else turnSin k-10
def hs (k : ℕ) := if k=0 then (0:ℤ) else turnSin k+10

theorem lc_lower (k : ℕ) (h : k ≤ 92160) : (lc k:ℝ) ≤ 10^10*cos (k*turnUnit) := by
  unfold lc
  split
  · next hk => simp [hk]; norm_num
  · push_cast; linarith only [(abs_le.mp (turnCos_ok (show k ≤ 184320 by omega))).2]

theorem ls_lower (k : ℕ) (h : k ≤ 92160) : (ls k:ℝ) ≤ 10^10*sin (k*turnUnit) := by
  unfold ls
  split
  · next hk =>
      rw [hk,show ((92160:ℕ):ℝ)*turnUnit=π/2 by unfold turnUnit; push_cast; ring,sin_pi_div_two]
      norm_num
  · push_cast; linarith only [(abs_le.mp (turnSin_ok (show k ≤ 184320 by omega))).2]

theorem hc_upper (k : ℕ) (h : k ≤ 92160) : 10^10*cos (k*turnUnit) ≤ (hc k:ℝ) := by
  unfold hc
  split
  · next hk =>
      rw [hk,show ((92160:ℕ):ℝ)*turnUnit=π/2 by unfold turnUnit; push_cast; ring,cos_pi_div_two]
      norm_num
  · push_cast; linarith only [(abs_le.mp (turnCos_ok (show k ≤ 184320 by omega))).1]

theorem hs_upper (k : ℕ) (h : k ≤ 92160) : 10^10*sin (k*turnUnit) ≤ (hs k:ℝ) := by
  unfold hs
  split
  · next hk => simp [hk]
  · push_cast; linarith only [(abs_le.mp (turnSin_ok (show k ≤ 184320 by omega))).1]

theorem angle_scale : turnUnit * 184320 = π := by unfold turnUnit; ring

theorem scaled_limit {k : ℕ} (hk : k ≤ 92160) : (k : ℝ) * turnUnit ≤ π/2 := by
  have e := mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℝ)).mpr hk) turnUnit_pos.le
  push_cast at e
  linarith only [e,angle_scale]

def upperForm (x y : ℤ) (t : ℕ) : ℤ :=
  x*(if x<0 then lc t else hc t) +
  y*(if y<0 then ls t else hs t)

theorem le_upperForm (x y : ℤ) (t : ℕ) (ht : t ≤ 92160) :
    10^10*((x:ℝ)*cos (t*turnUnit)+(y:ℝ)*sin (t*turnUnit)) ≤ (upperForm x y t : ℝ) := by
  have linear (x l u : ℤ) (s : ℝ) (hl : (l:ℝ) ≤ 10^10*s) (hu : 10^10*s ≤ (u:ℝ)) :
      (x:ℝ)*(10^10*s) ≤ ((x*(if x<0 then l else u) : ℤ) : ℝ) := by
    rw [Int.cast_mul]
    split
    · next h => exact mul_le_mul_of_nonpos_left hl ((Int.cast_lt_zero.mpr h).le)
    · next h => exact mul_le_mul_of_nonneg_left hu (Int.cast_nonneg (not_lt.mp h))
  rw [upperForm,Int.cast_add]
  linarith only [linear x _ _ _ (lc_lower t ht) (hc_upper t ht),
    linear y _ _ _ (ls_lower t ht) (hs_upper t ht)]

/-- Test a strict upper bound on an interval starting at zero. -/
def clearRay (x y z : ℤ) (k : ℕ) : Bool :=
  decide (x < z ∧ (((x ≤ 0 ∨ y ≤ 0) ∧ y < z) ∨
    (0 ≤ z ∧ x*x + y*y < z*z) ∨
    (upperForm x y k < z*10000000000 ∧
      (x ≤ 0 ∨ y ≤ 0 ∨ x*hs k ≤ y*lc k))))

theorem clearRay_lt {x y z : ℤ} {k : ℕ} {t : ℝ} (hk : k ≤ 92160)
    (ht : 0 ≤ t) (hu : t ≤ k*turnUnit) (h : clearRay x y z k = true) :
    (x:ℝ)*cos t+(y:ℝ)*sin t < (z:ℝ) := by
  rw [clearRay,decide_eq_true_eq] at h
  have hz : (x:ℝ)<z := Int.cast_lt.mpr h.1
  have hup := scaled_limit hk
  rcases h.2 with ⟨hx,hy⟩ | ⟨hn,h⟩ | ⟨hf,h⟩
  · apply form_upper ⟨ht,hu.trans hup, le_rfl⟩ hz
    · simpa only [cos_pi_div_two,sin_pi_div_two,mul_zero,mul_one,zero_add] using
        (Int.cast_lt (R:=ℝ)).mpr hy
    · rcases hx with h|h
      · exact .inl (Int.cast_nonpos.mpr h)
      · exact .inr (.inl (Int.cast_nonpos.mpr h))
  · have hv := (Int.cast_lt (R:=ℝ)).mpr h
    push_cast at hv
    have hn' := (Int.cast_nonneg (R:=ℝ)) hn
    by_contra! hh
    have e : ((x:ℝ)*cos t+(y:ℝ)*sin t)^2 + ((x:ℝ)*sin t-(y:ℝ)*cos t)^2 =
        (x:ℝ)^2 + (y:ℝ)^2 := by
      linear_combination ((x:ℝ)^2+(y:ℝ)^2)*sin_sq_add_cos_sq t
    linarith only [e,hv,pow_le_pow_left₀ hn' hh 2,sq_nonneg ((x:ℝ)*sin t-(y:ℝ)*cos t)]
  · apply form_upper ⟨ht,hu,hup⟩ hz
    · have hf' := (Int.cast_lt (R:=ℝ)).mpr hf
      push_cast at hf'
      linarith only [hf',le_upperForm x y k hk]
    · by_cases hx : x ≤ 0
      · exact .inl (Int.cast_nonpos.mpr hx)
      by_cases hy : y ≤ 0
      · exact .inr (.inl (Int.cast_nonpos.mpr hy))
      refine .inr (.inr (.inl ?_))
      have he := (Int.cast_le (R:=ℝ)).mpr ((h.resolve_left hx).resolve_left hy)
      push_cast at he
      linarith only [he,
        mul_le_mul_of_nonneg_left (hs_upper k hk) ((Int.cast_nonneg (R:=ℝ)) (le_of_not_ge hx)),
        mul_le_mul_of_nonneg_left (lc_lower k hk) ((Int.cast_nonneg (R:=ℝ)) (le_of_not_ge hy))]

def rad (k : ℤ) := (k:ℝ)*turnUnit

theorem rad_add (k j : ℤ) : rad (k+j) = rad k + rad j := by
  simp [rad, add_mul]

theorem rad_sub (k j : ℤ) : rad (k-j) = rad k - rad j := by
  simp [rad, sub_mul]

theorem rad_neg (k : ℤ) : rad (-k) = -rad k := by simp [rad]

theorem rad_mono {k j : ℤ} (h : k ≤ j) : rad k ≤ rad j :=
  mul_le_mul_of_nonneg_right (Int.cast_le.mpr h) turnUnit_pos.le

theorem rad_nat (k : ℕ) : rad k = k*turnUnit := by simp [rad]

lemma quarter : rad 92160 = π/2 := by unfold rad; push_cast; linarith only [angle_scale]
lemma minus_quarter : rad (-92160) = -π/2 := by rw [rad_neg,quarter]; ring
lemma half : rad 184320 = π := by unfold rad; push_cast; linarith only [angle_scale]
lemma eighth : rad 46080 = π/4 := by unfold rad; push_cast; linarith only [angle_scale]
lemma full : rad 368640 = 2*π := by unfold rad; push_cast; linarith only [angle_scale]
lemma zero_deg : rad 0 = 0 := by simp [rad]

def bandRay (x y z : ℤ) (l k : ℕ) : Bool :=
  clearRay x y z k || clearRay y x z (92160-l) ||
  decide ((x ≤ 0 ∨ y ≤ 0) ∧ upperForm x y l < z*10000000000 ∧ upperForm x y k < z*10000000000)

lemma bandRay_lt {x y z : ℤ} {l k : ℕ} {t : ℝ} (hk : k ≤ 92160)
    (hl : l ≤ 92160) (ht : l*turnUnit ≤ t) (hu : t ≤ k*turnUnit)
    (h : bandRay x y z l k = true) :
    (x:ℝ)*cos t+(y:ℝ)*sin t < (z:ℝ) := by
  have hz : 0 ≤ (l:ℝ)*turnUnit := mul_nonneg (Nat.cast_nonneg _) turnUnit_pos.le
  simp only [bandRay,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with (h|h)|⟨hs,h1,h2⟩
  · exact clearRay_lt hk (hz.trans ht) hu h
  · have h0 := scaled_limit hk
    have h' : π/2-t ≤ ((92160-l:ℕ):ℝ)*turnUnit := by
      rw [Nat.cast_sub hl]
      push_cast
      linarith only [angle_scale,ht]
    have hh := clearRay_lt (Nat.sub_le 92160 l) (show 0 ≤ π/2-t by linarith) h' h
    rwa [sin_pi_div_two_sub,cos_pi_div_two_sub,add_comm] at hh
  · have eval_at {j : ℕ} (hj : j ≤ 92160) (hh : upperForm x y j < z*10000000000) :
        (x:ℝ)*cos (j*turnUnit)+(y:ℝ)*sin (j*turnUnit) < (z:ℝ) := by
      have hu' := Int.cast_lt (R:=ℝ) |>.mpr hh
      push_cast at hu'
      linarith only [hu',le_upperForm x y j hj]
    have hlo := eval_at hl h1
    have hhi := eval_at hk h2
    have hsg : 0 ≤ -(x:ℝ) ∨ 0 ≤ -(y:ℝ) :=
      hs.imp (fun h => neg_nonneg.mpr (Int.cast_nonpos.mpr h))
        (fun h => neg_nonneg.mpr (Int.cast_nonpos.mpr h))
    let f (a : ℝ) := -(x:ℝ)*cos a + -(y:ℝ)*sin a
    let b := min (f (l*turnUnit)) (f (k*turnUnit))
    have hbot : -(z:ℝ) < b := lt_min (by unfold f; linarith) (by unfold f; linarith)
    have hh := form_lower (x := -(x:ℝ)) (y := -(y:ℝ)) (z := b)
      ⟨hz,ht,hu,scaled_limit hk⟩ (min_le_left _ _) (min_le_right _ _) hsg
    linarith only [hbot,hh]

def fan (w v : Cell) (l k : ℕ) : Bool :=
  bandRay (v.c-50000) (-v.b-50000) (50000+w.a) l k &&
  bandRay (-v.a-50000) (v.d-50000) (50000-w.c) l k &&
  bandRay (v.d-50000) (v.c-50000) (50000+w.b) l k &&
  bandRay (-v.b-50000) (-v.a-50000) (50000-w.d) l k &&
  bandRay (-w.a-50000) (-w.b-50000) (50000-v.c) l k &&
  bandRay (w.c-50000) (w.d-50000) (50000+v.a) l k &&
  bandRay (-w.b-50000) (w.c-50000) (50000-v.d) l k &&
  bandRay (w.d-50000) (-w.a-50000) (50000+v.b) l k

theorem fan_lt {w v : Cell} {q r : Square} {l k : ℕ}
    (hl : l ≤ 92160) (hk : k ≤ 92160) (h : fan w v l k = true)
    (hq : Fits w q) (hr : Fits v r) (ho : l*turnUnit ≤ r.θ-q.θ)
    (hd : ∀ p, q.inside p → ¬r.inside p) : q.θ + k*turnUnit < r.θ := by
  by_contra! hh
  have ht : 0 ≤ r.θ-q.θ := (mul_nonneg (Nat.cast_nonneg _) turnUnit_pos.le).trans ho
  have hu : r.θ-q.θ ≤ k*turnUnit := by linarith
  have hm : r.θ-q.θ ≤ π/2 := hu.trans (scaled_limit hk)
  have hc : 0 ≤ cos (r.θ-q.θ) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],hm⟩
  have hs : 0 ≤ sin (r.θ-q.θ) := sin_nonneg_of_nonneg_of_le_pi ht (by linarith [pi_pos])
  have e := sat hd
  simp only [abs_of_nonneg hc,abs_of_nonneg hs,le_abs] at e
  simp only [fan,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩ := h
  rcases e with (e|e)|(e|e)|(e|e)|(e|e)
  · have f := bandRay_lt hk hl ho hu h1
    push_cast at f
    linarith only [e,f,hq.1,mul_le_mul_of_nonneg_right hr.2.2.1 hc,
      mul_le_mul_of_nonneg_right hr.2.1 hs]
  · have f := bandRay_lt hk hl ho hu h2
    push_cast at f
    linarith only [e,f,hq.2.2.1,mul_le_mul_of_nonneg_right hr.1 hc,
      mul_le_mul_of_nonneg_right hr.2.2.2 hs]
  · have f := bandRay_lt hk hl ho hu h3
    push_cast at f
    linarith only [e,f,hq.2.1,mul_le_mul_of_nonneg_right hr.2.2.2 hc,
      mul_le_mul_of_nonneg_right hr.2.2.1 hs]
  · have f := bandRay_lt hk hl ho hu h4
    push_cast at f
    linarith only [e,f,hq.2.2.2,mul_le_mul_of_nonneg_right hr.2.1 hc,
      mul_le_mul_of_nonneg_right hr.1 hs]
  · have f := bandRay_lt hk hl ho hu h5
    push_cast at f
    linarith only [e,f,hr.2.2.1,mul_le_mul_of_nonneg_right hq.1 hc,
      mul_le_mul_of_nonneg_right hq.2.1 hs]
  · have f := bandRay_lt hk hl ho hu h6
    push_cast at f
    linarith only [e,f,hr.1,mul_le_mul_of_nonneg_right hq.2.2.1 hc,
      mul_le_mul_of_nonneg_right hq.2.2.2 hs]
  · have f := bandRay_lt hk hl ho hu h7
    push_cast at f
    linarith only [e,f,hr.2.2.2,mul_le_mul_of_nonneg_right hq.2.1 hc,
      mul_le_mul_of_nonneg_right hq.2.2.1 hs]
  · have f := bandRay_lt hk hl ho hu h8
    push_cast at f
    linarith only [e,f,hr.2.1,mul_le_mul_of_nonneg_right hq.2.2.2 hc,
      mul_le_mul_of_nonneg_right hq.1 hs]



def slab (w v : Cell) (l u : ℤ) : Bool :=
  decide (u < 0 ∨ 92160 < l) ||
    fan w v l.toNat (min 92160 u.toNat)

theorem slab_elim {w v : Cell} {q o : Square} {l u : ℤ}
    (hb : slab w v l u = true) (hq : Fits w q) (ho : Fits v o)
    (hd : ∀ p, q.inside p → ¬o.inside p)
    (hl : rad l ≤ o.θ-q.θ) (hu : o.θ-q.θ ≤ rad u)
    (h0 : 0 ≤ o.θ-q.θ) (h1 : o.θ-q.θ ≤ π/2) : False := by
  have hL : l ≤ 92160 := by
    by_contra! h
    have h' := mul_lt_mul_of_pos_right (Int.cast_lt (R:=ℝ) |>.mpr h) turnUnit_pos
    have aux : rad 92160 < rad l := h'
    rw [quarter] at aux
    linarith
  have hU : 0 ≤ u := by
    by_contra! h
    have h' := mul_lt_mul_of_pos_right (Int.cast_lt (R:=ℝ) |>.mpr h) turnUnit_pos
    have aux : rad u < rad 0 := h'
    rw [zero_deg] at aux
    linarith
  simp only [slab,Bool.or_eq_true,decide_eq_true_eq] at hb
  have he := hb.resolve_left (by omega)
  have hlo : (l.toNat:ℝ)*turnUnit ≤ o.θ-q.θ := by
    rcases le_total 0 l with h|h
    · rw [← rad_nat,Int.toNat_of_nonneg h]
      exact hl
    · rw [Int.toNat_of_nonpos h,Nat.cast_zero,zero_mul]
      exact h0
  have hhi : o.θ-q.θ ≤ (↑(min 92160 u.toNat) : ℝ)*turnUnit := by
    rcases le_total 92160 u.toNat with h|h
    · rw [min_eq_left h,← rad_nat,show ((92160:ℕ):ℤ) = 92160 by rfl,quarter]
      exact h1
    · rw [min_eq_right h,← rad_nat,Int.toNat_of_nonneg hU]
      exact hu
  have e := fan_lt (by omega) (min_le_left _ _) he hq ho hlo hd
  linarith only [e,hhi]

def test (w v : Cell) (l u : ℤ) : Bool :=
  decide (u ≤ l) || (decide (-92160 ≤ l ∧ u ≤ 460800) &&
    slab w.turn v (l+92160) (u+92160) &&
    slab w v l u &&
    slab w v.turn (l-92160) (u-92160) &&
    slab w v.turn.turn (l-184320) (u-184320) &&
    slab w v.turn.turn.turn (l-276480) (u-276480) &&
    slab w v.turn.turn.turn.turn (l-368640) (u-368640))

theorem test_sound {w v : Cell} {q o : Square} {l u : ℤ}
    (hb : test w v l u = true) (hq : Fits w q) (ho : Fits v o)
    (hd : ∀ p, q.inside p → ¬o.inside p)
    (hl : (l:ℝ)*turnUnit ≤ o.θ-q.θ) : (u:ℝ)*turnUnit ≤ o.θ-q.θ := by
  change rad l ≤ _ at hl
  change rad u ≤ _
  simp only [test,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hb
  rcases hb with h | ⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,a⟩,b⟩,c⟩,d⟩,e⟩,f⟩
  · exact (rad_mono h).trans hl
  by_contra! hu
  have hneg := rad_mono h0
  rw [minus_quarter] at hneg
  have hpos := rad_mono h1
  have h3 : rad 276480 = 3*π/2 := by unfold rad turnUnit; push_cast; ring
  rw [show (460800:ℤ) = 92160+368640 from rfl,rad_add,quarter,full] at hpos
  have hdq (p) (hp : (Three.turn q).inside p) := hd p ((turn_inside q p).mp hp)
  have hdo (p) (hp : q.inside p) (hr : (Three.turn o).inside p) :=
    hd p hp ((turn_inside o p).mp hr)
  have hdo' (p) (hp : q.inside p) (hr : (Three.turn (Three.turn o)).inside p) :=
    hdo p hp ((turn_inside (Three.turn o) p).mp hr)
  have hd3 (p) (hp : q.inside p) (hr : (Three.turn (Three.turn (Three.turn o))).inside p) :=
    hdo' p hp ((turn_inside _ p).mp hr)
  have hd4 (p) (hp : q.inside p) (hr : (Three.turn (Three.turn (Three.turn (Three.turn o)))).inside p) :=
    hd3 p hp ((turn_inside _ p).mp hr)
  rcases le_total (o.θ-q.θ) 0 with ha|ha
  · apply slab_elim a hq.turn ho hdq
    all_goals simp only [rad_add,quarter,Three.turn]; linarith
  rcases le_total (o.θ-q.θ) (π/2) with hbs|hbs
  · exact slab_elim b hq ho hd hl hu.le ha hbs
  rcases le_total (o.θ-q.θ) π with he|he
  · apply slab_elim c hq ho.turn hdo
    all_goals simp only [rad_sub,quarter,Three.turn]; linarith
  rcases le_total (o.θ-q.θ) (3*π/2) with hi|hi
  · apply slab_elim d hq ho.turn.turn hdo'
    all_goals simp only [rad_sub,half,Three.turn]; linarith
  rcases le_total (o.θ-q.θ) (2*π) with hh|hh
  · apply slab_elim e hq ho.turn.turn.turn hd3
    all_goals simp only [rad_sub,h3,Three.turn]; linarith
  apply slab_elim f hq ho.turn.turn.turn.turn hd4
  all_goals simp only [rad_sub,full,Three.turn]; linarith

end
end ElevenPilot.TurnJump
