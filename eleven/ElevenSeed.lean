module
public import ElevenArm
@[expose] public section

/-!
## Starting a chain of outer squares at an inner coordinate box

A proposed bound on the first separating normal is checked in the
four quadrants of the inner frame. Each quadrant is a two-term
trigonometric inequality over an interval. Large sentinel values are
allowed only if the entire height bin is proved impossible.
-/
namespace ElevenPilot.StarterPanel
open Twelve Twelve.Three Real

def sector (x y z l u : ℤ) : Bool :=
  decide (u < 0 ∨ 2880 < l) ||
    bandForm (-50000000-1000*x) (-50000000-1000*y) z l.toNat (min 2880 u.toNat)

def exclude (w : Cell) (z l u : ℤ) : Bool :=
  sector (-w.c) (-w.d) z (l+5760) (u+5760) &&
  sector (-w.d) w.a z (l+2880) (u+2880) &&
  sector w.a w.b z l u &&
  sector w.b (-w.c) z (l-2880) (u-2880)

def bound (w : Cell) (z l p : ℤ) : Bool :=
  decide (50000000 ≤ z ∨ p ≤ 32*l) ||
  if p ≤ 184320 then exclude w z l ((p+31)/32)
  else exclude w z (-5760) 5760

def seed (P : Panel) (m : ℕ) (w : Cell) (b : ℤ) (A : ℕ) : Bool :=
  decide (-1440 ≤ b) &&
  each P.n (fun i => bound w (P.lower (P.rev i)) (b-Packed.read m i) (Packed.read A i))

noncomputable section
set_option maxHeartbeats 1000000

private theorem sector_sound {x y z l u : ℤ} {a X Y h : ℝ}
    (hc : sector x y z l u = true)
    (hx : (x:ℝ) ≤ 100000*X) (hy : (y:ℝ) ≤ 100000*Y)
    (hl : degrees l ≤ a) (hu : a ≤ degrees u) (ha : 0 ≤ a) (ha' : a ≤ π/2)
    (hh : (z:ℝ)/10^8 ≤ -h) :
    h < X*cos a+Y*sin a+(|cos a|+|sin a|)/2 := by
  have h₀ : l ≤ 2880 := by
    by_contra! hn
    have hp := mul_lt_mul_of_pos_right ((Int.cast_lt (R:=ℝ)).mpr hn) unit_pos
    change degrees 2880 < degrees l at hp
    rw [quarter] at hp
    linarith
  have h₁ : 0 ≤ u := by
    by_contra! hn
    have hp := mul_lt_mul_of_pos_right ((Int.cast_lt (R:=ℝ)).mpr hn) unit_pos
    change degrees u < degrees 0 at hp
    rw [zero_deg] at hp
    linarith
  simp only [sector,Bool.or_eq_true,decide_eq_true_eq] at hc
  have h₂ : (l.toNat:ℝ)*unit ≤ a := by
    rcases le_total 0 l with he | he
    · rw [←degrees_nat,Int.toNat_of_nonneg he]; exact hl
    · rw [Int.toNat_eq_zero.mpr he,Nat.cast_zero,zero_mul]; exact ha
  have h₃ : a ≤ (↑(min 2880 u.toNat):ℝ)*unit := by
    rcases le_total 2880 u.toNat with he | he
    · rw [min_eq_left he,← degrees_nat]
      simpa only [Nat.cast_ofNat,quarter] using ha'
    · rw [min_eq_right he,←degrees_nat,Int.toNat_of_nonneg h₁]; exact hu
  have ht := bandForm_lt (min_le_left _ _) (by omega) h₂ h₃ (hc.resolve_left (by omega))
  have hco := cos_nonneg_of_mem_Icc (show a ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith,ha'⟩)
  have hsi := sin_nonneg_of_nonneg_of_le_pi ha (by linarith [pi_pos])
  rw [abs_of_nonneg hco,abs_of_nonneg hsi]
  push_cast at ht
  linarith only [ht,hh,mul_le_mul_of_nonneg_right hx hco,mul_le_mul_of_nonneg_right hy hsi]

theorem exclude_sound {w : Cell} {q : Square} {a h : ℝ} {z l u : ℤ}
    (hc : exclude w z l u = true) (hw : Fits w q)
    (hl : degrees l ≤ a-q.θ) (hu : a-q.θ ≤ degrees u)
    (ha : -π ≤ a-q.θ) (ha' : a-q.θ ≤ π) (hh : (z:ℝ)/10^8 ≤ -h)
    (he : roofHeight q a ≤ h) : False := by
  simp only [exclude,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨hm2,hm1⟩,h0⟩,h1⟩ := hc
  have hx : (↑(-w.c:ℤ):ℝ) ≤ 100000*(-q.a) := by push_cast; linarith only [hw.2.2.1]
  have hy : (↑(-w.d:ℤ):ℝ) ≤ 100000*(-q.b) := by push_cast; linarith only [hw.2.2.2]
  rw [roof_eq] at he
  rcases le_total (a-q.θ) (-π/2) with he₁|he₁
  · have v := sector_sound (a:=a-q.θ+π) hm2 hx hy
      (by rw [degrees_add,half]; linarith) (by rw [degrees_add,half]; linarith)
      (by linarith) (by linarith) hh
    rw [cos_add_pi,sin_add_pi,abs_neg,abs_neg] at v
    linarith only [v,he]
  rcases le_total (a-q.θ) 0 with he₂|he₂
  · have v := sector_sound (a:=a-q.θ+π/2) hm1 hy hw.1
      (by rw [degrees_add,quarter]; linarith) (by rw [degrees_add,quarter]; linarith)
      (by linarith) (by linarith) hh
    rw [cos_add_pi_div_two,sin_add_pi_div_two,abs_neg] at v
    linarith only [v,he]
  rcases le_total (a-q.θ) (π/2) with he₃|he₃
  · exact (not_lt_of_ge he) (sector_sound h0 hw.1 hw.2.1 hl hu he₂ he₃ hh)
  · have v := sector_sound (a:=a-q.θ-π/2) h1 hw.2.1 hx
      (by rw [degrees_sub,quarter]; linarith) (by rw [degrees_sub,quarter]; linarith)
      (by linarith) (by linarith) hh
    rw [cos_sub_pi_div_two,sin_sub_pi_div_two,abs_neg] at v
    linarith only [v,he]

theorem bound_sound {w : Cell} {q : Square} {a h : ℝ} {z l p : ℤ}
    (hc : bound w z l p = true) (hw : Fits w q)
    (hl : degrees l ≤ a-q.θ) (hl' : -π ≤ a-q.θ) (hh : (z:ℝ)/10^8 ≤ -h)
    (he : roofHeight q a ≤ h) (hp : -1/2 < h) :
    q.θ + (p:ℝ)*turnUnit ≤ a := by
  simp only [bound,Bool.or_eq_true,decide_eq_true_eq] at hc
  rcases hc with (hz|hk)|hx
  · have ht : (50000000:ℝ) ≤ z := by exact_mod_cast hz
    linarith only [ht,hh,hp]
  · have ht : (p:ℝ) ≤ 32*l := by exact_mod_cast hk
    unfold degrees unit at hl
    unfold turnUnit
    linarith only [hl,mul_le_mul_of_nonneg_right ht pi_pos.le]
  by_contra! hn
  split at hx
  · next ht =>
      have h₀ : (p:ℝ) ≤ 184320 := by exact_mod_cast ht
      have h₁ : (p:ℝ) ≤ 32*↑((p+31)/32:ℤ) := by exact_mod_cast (show p ≤ 32*((p+31)/32) by omega)
      unfold turnUnit at hn
      exact exclude_sound hx hw hl
        (by unfold degrees unit; linarith only [hn,mul_le_mul_of_nonneg_right h₁ pi_pos.le])
        hl' (by linarith only [hn,mul_le_mul_of_nonneg_right h₀ pi_pos.le]) hh he
  · obtain ⟨k,⟨h₀,h₁⟩,_⟩ := existsUnique_sub_zsmul_mem_Ico (show 0<2*π by positivity) (a-q.θ) (-π)
    simp only [zsmul_eq_mul] at h₀ h₁
    have hu : a-k*(2*π)-q.θ ≤ π := by linarith only [h₁]
    have hm : -π ≤ a-k*(2*π)-q.θ := by linarith only [h₀]
    exact exclude_sound hx hw (by rwa [degrees_neg,half]) (by rwa [half])
      hm hu hh (by rw [roof_period]; exact he)

theorem seed_sound {w : Cell} {q o : Square} {a h : ℝ} {P : Panel} {m A : ℕ} {b : ℤ}
    (hc : seed P m w b A = true) (hm : arms P m = true) (hw : Fits w q)
    (ho : Normalized o) (oo : ¬Inner o) (hf : o.far ≤ R^2)
    (hs : Starter q o a h) (hd : q.θ+degrees b ≤ direction o) : P.Tracks A q.θ a h := by
  intro i hi
  rw [seed,Bool.and_eq_true,decide_eq_true_eq] at hc
  have ha := each_sound hm i hi.1
  have hx := arm_sound ho oo hf hs.enter hs.near hi.2.1 ha
  have h₀ := degrees_mono hc.1
  rw [degrees_neg,eighth] at h₀
  have h₁ := degrees_mono (show Packed.read m i ≤ 2880 by
    simp only [armTest,decide_eq_true_eq] at ha; omega)
  rw [quarter] at h₁
  exact bound_sound (each_sound hc.2 i hi.1) hw
    (by rw [degrees_sub]; linarith only [hd,(abs_le.mp hx).1])
    (by linarith only [hd,h₀,h₁,(abs_le.mp hx).1,pi_pos]) hi.2.2 hs.left.le hs.near

end
end ElevenPilot.StarterPanel
