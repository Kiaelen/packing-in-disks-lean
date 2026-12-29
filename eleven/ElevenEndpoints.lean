module
public import ElevenFrames
public import ElevenArcSide
public import CenterEleven
@[expose] public section

/-!
# Local polar angles and lower bounds on the right arc endpoint

Coordinates use the same hundred-thousandth grid as the separation
tests. The last face in the endpoint formula matters only for a
negative local center direction with the right edge short of the circle.
-/
namespace ElevenPilot
open Twelve Twelve.Three Real ElevenOuter
noncomputable section
set_option maxHeartbeats 1200000

structure Normalized (q : Square) : Prop where
  large : 0 < q.a
  folded : |q.b| ≤ q.a
  central : 1/16 < d2 q
  wall : (q.a+1/2)^2+(|q.b|+1/2)^2 ≤ (1107/500)^2

def direction (q : Square) : ℝ := q.θ + beta q.a q.b
def endpoint (q : Square) : ℝ := q.θ + hi q.a q.b
def startpoint (q : Square) : ℝ := q.θ + lo q.a q.b
def mirror (q : Square) : Square := ⟨q.a,-q.b,-q.θ⟩
def reflect (w : Cell) : Cell := ⟨w.a,-w.d,w.c,-w.b⟩

theorem norm_mirror {q : Square} (h : Normalized q) : Normalized (mirror q) := by
  refine ⟨h.large,?_,?_,?_⟩
  · simpa only [mirror,abs_neg] using h.folded
  · simpa only [mirror,d2,neg_sq] using h.central
  · simpa only [mirror,abs_neg] using h.wall

theorem fits_mirror {q : Square} {w : Cell} (h : Fits w q) : Fits (reflect w) (mirror q) := by
  simp only [Fits,reflect,mirror,Int.cast_neg,mul_neg,neg_le_neg_iff]
  exact ⟨h.1,h.2.2.2,h.2.2.1,h.2.1⟩

theorem direction_mirror (q : Square) : direction (mirror q) = -direction q := by
  simp only [direction,mirror,beta_neg]; ring

theorem endpoint_mirror (q : Square) : endpoint (mirror q) = -startpoint q := by
  simp only [endpoint,mirror,startpoint,lo]; ring

theorem mirror_inside (q : Square) (p : Point) :
    (mirror q).inside p ↔ q.inside (p.1,-p.2) := by
  simp only [Square.inside,mirror,frame,cos_neg,sin_neg,neg_mul,mul_neg]
  rw [show p.2*cos q.θ - -(p.1*sin q.θ) - -q.b =
      -(-(p.2*cos q.θ) - p.1*sin q.θ - q.b) by ring,abs_neg]

theorem sep_mirror {q o : Square} (h : ∀ p, q.inside p → ¬o.inside p) :
    ∀ p, (mirror q).inside p → ¬(mirror o).inside p :=
  fun p hq ho => h _ ((mirror_inside q p).mp hq) ((mirror_inside o p).mp ho)

theorem beta_limit {q : Square} (h : Normalized q) :
    -(π/4) ≤ beta q.a q.b ∧ beta q.a q.b ≤ π/4 := by
  have h₁ : -1 ≤ q.b/q.a := by rw [le_div_iff₀ h.large]; linarith [(abs_le.mp h.folded).1]
  have h₂ : q.b/q.a ≤ 1 := (div_le_one h.large).mpr ((le_abs_self _).trans h.folded)
  rw [beta,←arctan_one,←arctan_neg]
  exact ⟨arctan_mono h₁,arctan_mono h₂⟩

lemma beta_le_test {q : Square} (h : Normalized q) {t : ℝ} (ht : |t| < π/2)
    (hu : q.a*sin t ≤ q.b*cos t) : t ≤ beta q.a q.b := by
  have hcos := cos_pos_of_mem_Ioo (abs_lt.mp ht)
  have hs : tan t ≤ q.b/q.a := by
    rw [tan_eq_sin_div_cos,div_le_div_iff₀ hcos h.large,mul_comm]
    exact hu
  have hh := arctan_mono hs
  rw [arctan_tan (abs_lt.mp ht).1 (abs_lt.mp ht).2] at hh
  exact hh

def betaTest (w : Cell) (k : ℤ) : Bool :=
  decide (k ≤ -1440) || (decide (k ≤ 1440) &&
  if 0 ≤ k then decide (highForm (-w.b) w.c k.toNat ≤ 0)
  else decide (highForm (-w.b) (-w.a) (-k).toNat ≤ 0))

theorem beta_sound {q : Square} {w : Cell} (hn : Normalized q) (hw : Fits w q)
    {k : ℤ} (h : betaTest w k = true) : degrees k ≤ beta q.a q.b := by
  by_cases hl : k ≤ -1440
  · have hh := degrees_mono hl
    rw [degrees_neg,eighth] at hh
    exact hh.trans (beta_limit hn).1
  simp only [betaTest,decide_eq_false hl,Bool.false_or,Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨hu,h⟩ := h
  split at h
  · next hk =>
      have ha : k.toNat ≤ 1440 := by omega
      have hp := degrees_mono (show (k.toNat:ℤ) ≤ 1440 by omega)
      rw [degrees_nat,eighth] at hp
      have h0 : 0 ≤ (k.toNat:ℝ)*unit := mul_nonneg (by positivity) unit_pos.le
      have ht : |(k.toNat:ℝ)*unit| < π/2 := by rw [abs_of_nonneg h0]; linarith [pi_pos]
      have h1 := le_highForm (-w.b) w.c k.toNat (by omega)
      have h2 := (Int.cast_nonpos (R:=ℝ)).mpr (of_decide_eq_true h)
      have h3 := mul_le_mul_of_nonneg_right hw.2.2.1
        (sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos]))
      have h4 := mul_le_mul_of_nonneg_right hw.2.1
        (cos_pos_of_mem_Ioo (abs_lt.mp ht)).le
      rw [← Int.toNat_of_nonneg hk, degrees_nat]
      apply beta_le_test hn ht
      push_cast at h1
      linarith only [h1,h2,h3,h4]
  · next hk =>
      have ha : (-k).toNat ≤ 1440 := by omega
      have hp := degrees_mono (show ((-k).toNat:ℤ) ≤ 1440 by omega)
      rw [degrees_nat,eighth] at hp
      have h0 : 0 ≤ ((-k).toNat:ℝ)*unit := mul_nonneg (by positivity) unit_pos.le
      have ht : |((-k).toNat:ℝ)*unit| < π/2 := by rw [abs_of_nonneg h0]; linarith [pi_pos]
      have h1 := le_highForm (-w.b) (-w.a) (-k).toNat (by omega)
      have h2 := (Int.cast_nonpos (R:=ℝ)).mpr (of_decide_eq_true h)
      have h3 := mul_le_mul_of_nonneg_right hw.1
        (sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos]))
      have h4 := mul_le_mul_of_nonneg_right hw.2.1
        (cos_pos_of_mem_Ioo (abs_lt.mp ht)).le
      rw [show k = -(((-k).toNat):ℤ) from by omega,degrees_neg,degrees_nat]
      apply beta_le_test hn (by rwa [abs_neg])
      push_cast at h1
      rw [sin_neg,cos_neg]
      linarith only [h1,h2,h3,h4]

def upperSin (k : ℤ) : ℤ :=
  if 0 ≤ k then sinHigh k.natAbs else -sinLow k.natAbs

lemma high_sin {k : ℤ} (hk : k.natAbs ≤ 2880) :
    10^8 * sin (degrees k) ≤ (upperSin k:ℝ) := by
  unfold upperSin
  split
  · next h =>
      have e : (k.natAbs:ℝ)*unit = degrees k := by
        rw [← degrees_nat,Int.natCast_natAbs,abs_of_nonneg h]
      rw [← e]
      exact le_sinHigh k.natAbs hk
  · next h =>
      have e : degrees k = -((k.natAbs:ℝ)*unit) := by
        rw [← degrees_nat,Int.natCast_natAbs,abs_of_neg (by omega : k < 0),
          degrees_neg,neg_neg]
      rw [e,sin_neg,Int.cast_neg,mul_neg,neg_le_neg_iff]
      exact sinLow_le k.natAbs hk

lemma cos_window {k : ℤ} (hk : k.natAbs ≤ 2880) :
    (cosLow k.natAbs:ℝ) ≤ 10^8 * cos (degrees k) ∧
    10^8 * cos (degrees k) ≤ (cosHigh k.natAbs:ℝ) := by
  have e : cos ((k.natAbs:ℝ)*unit) = cos (degrees k) := by
    rw [← degrees_nat,Int.natCast_natAbs]
    rcases le_total 0 k with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,degrees_neg,cos_neg]
  rw [← e]
  exact ⟨cosLow_le _ hk,le_cosHigh _ hk⟩

def endpointTest (w : Cell) (k : ℤ) : Bool :=
  decide (k.natAbs < 2880 ∧
    (k ≤ 0 ∨ (w.c-50000)*100000000 < 133300*cosLow k.natAbs) ∧
    133300*upperSin k < (w.b+50000)*100000000 ∧
    (0 ≤ w.b ∨ 83300 ≤ w.a ∨
      (k < 0 ∧ 133300*cosHigh k.natAbs < (w.a+50000)*100000000)))

theorem endpoint_sound {q : Square} {w : Cell} (hw : Fits w q)
    {k : ℤ} (h : endpointTest w k = true) : degrees k ≤ hi q.a q.b := by
  simp only [endpointTest,decide_eq_true_eq] at h
  obtain ⟨h0,h1,h2,h3⟩ := h
  have he : |degrees k| < π/2 := by
    have e := mul_lt_mul_of_pos_right ((Int.cast_lt (R:=ℝ)).mpr
      (show |k| < 2880 from by rw [← Int.natCast_natAbs]; omega)) unit_pos
    change degrees |k| < degrees 2880 at e
    rw [quarter] at e
    simpa only [degrees,Int.cast_abs,abs_mul,abs_of_pos unit_pos] using e
  have hc := cos_window h0.le
  have hs := high_sin h0.le
  simp only [hi,le_min_iff]
  refine ⟨?_,?_,?_⟩
  · rcases h1 with hv|hv
    · exact le_trans ((degrees_mono hv).trans_eq zero_deg) (arccos_nonneg _)
    · have hxy := (Int.cast_lt (R:=ℝ)).mpr hv
      push_cast at hxy
      have hh : q.a-1/2 < r*cos (degrees k) := by
        unfold r
        linarith only [hxy,hc.1,hw.2.2.1]
      exact (le_abs_self _).trans ((above_near he).mpr hh).le
  · have hb := (Int.cast_lt (R:=ℝ)).mpr h2
    push_cast at hb
    apply le_of_lt
    apply (sin_upper (abs_lt.mp he).1.le (abs_lt.mp he).2).mpr
    unfold r
    linarith only [hb,hs,hw.2.1]
  · split
    · next hy =>
        rcases h3 with hα | hα | ⟨hα,hβ⟩
        · have hc' := Int.cast_nonneg (R:=ℝ) hα
          linarith only [hc',hy.1,hw.2.1]
        · have hc' := (Int.cast_le (R:=ℝ)).mpr hα
          push_cast at hc'
          have hq := hy.2
          unfold r at hq
          linarith only [hc',hq,hw.1]
        · have hv := (Int.cast_lt (R:=ℝ)).mpr hβ
          push_cast at hv
          have ha : 0 < -degrees k := neg_pos.mpr (mul_neg_of_neg_of_pos
            ((Int.cast_lt_zero (R:=ℝ)).mpr hα) unit_pos)
          have ht := (abs_lt.mp he).1
          have hh : r*cos (-degrees k) < q.a+1/2 := by
            rw [cos_neg]
            unfold r
            linarith only [hc.2,hv,hw.1]
          have hr := (below_far ha (by linarith only [ht])).mpr hh
          linarith only [hr]
    · exact (abs_lt.mp he).2.le

def rightTest (w : Cell) (k : ℤ) : Bool :=
  betaTest w (k-592) || endpointTest w k

theorem right_sound {q : Square} (hn : Normalized q) (ho : ¬Inner q)
    {w : Cell} (hw : Fits w q) {k : ℤ} (h : rightTest w k = true) :
    degrees k ≤ hi q.a q.b := by
  simp only [rightTest,Bool.or_eq_true] at h
  rcases h with h|h
  · have hl := beta_sound hn hw h
    rw [degrees_sub] at hl
    have ha := one_sided hn.folded (le_of_not_gt ho) hn.wall
    have e : degrees 592 = 37*π/360 := by unfold degrees unit; push_cast;ring
    linarith only [hl,ha,e]
  · exact endpoint_sound hw h

theorem beta_upper_sound {q : Square} (hn : Normalized q)
    {w : Cell} (hw : Fits w q) {k : ℤ} (h : betaTest (reflect w) k = true) :
    beta q.a q.b ≤ -degrees k := by
  have e := beta_sound (norm_mirror hn) (fits_mirror hw) h
  simp only [mirror,beta_neg] at e
  linarith only [e]

end
end ElevenPilot
