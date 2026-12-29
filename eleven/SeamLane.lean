module
public import SeamCover
public import SeamPins
@[expose] public section

/-! # A common region occupied by the fourth square of the band

Twelve test points suffice for the later angular constraints.  Each
lies in the open square for *every* pose in the verified cover, in the
frame fixed by the price of the left end.  The center ray is controlled
in the same frame. -/
namespace ElevenPilot.Pressure.Seam
open Real Twelve Twelve.Three ElevenOuter StarterPanel
set_option maxHeartbeats 2300000
set_option maxRecDepth 4096

def pin : ℕ → Pin
  | 0 => ⟨101000,22500⟩
  | 1 => ⟨104000,18400⟩
  | 2 => ⟨107500,14200⟩
  | 3 => ⟨111000,9650⟩
  | 4 => ⟨114500,5600⟩
  | 5 => ⟨118500,1200⟩
  | 6 => ⟨122000,-2250⟩
  | 7 => ⟨124000,-4060⟩
  | 8 => ⟨126000,-5450⟩
  | 9 => ⟨128500,-7680⟩
  | 10 => ⟨130000,-8640⟩
  | _ => ⟨135000,44000⟩

def headings (v : Region) : Bool :=
  let m := ((v.hi-18432+31)/32).toNat
  let n := ((v.lo-4096)/32).toNat
  decide (v.hi < v.lo) || (decide (18432 ≤ v.hi ∧ v.hi ≤ 92160 ∧ 4096 ≤ v.lo) &&
    bandForm (-v.box.b) v.box.c 0 m m &&
    bandForm v.box.d (-v.box.a) 0 n n)

def positioned (v : Region) := headings v && each 12 (fun i => guards v (pin i))

set_option maxHeartbeats 950000000 in
theorem position_check : each frame.count (fun i => positioned (frame.item i)) = true := by
  decide +kernel

noncomputable section
variable {o : Square} {z : ℝ} {v : Region}

theorem center (hn : Normalized o) (ho : ¬Inner o) :
    ∃ d : ℝ, 1 ≤ d ∧ d*cos ((face o).θ-direction o)=(face o).a ∧
      d*sin ((face o).θ-direction o)=(face o).b := by
  obtain ⟨d,hd,hx,hy,_⟩ := radial_center hn.folded (le_of_not_gt ho)
  refine ⟨d,hd,?_⟩
  unfold face direction
  split
  · simpa only [sub_add_cancel_left,cos_neg,sin_neg,mul_neg,neg_inj] using And.intro hx hy
  · simp only [add_sub_add_left_eq_sub,cos_pi_div_two_sub,sin_pi_div_two_sub]
    exact ⟨hy,hx⟩

theorem orient (hn : Normalized o) (ho : ¬Inner o)
    (h : Located v (face o) z) (hp : headings v = true) :
    tick 4096 ≤ direction o-z ∧ direction o-z ≤ tick 18432 := by
  have hle : v.lo ≤ v.hi := by
    by_contra! h'
    exact not_lt_of_ge (h.lower.trans h.upper)
      (mul_lt_mul_of_pos_right (Int.cast_lt (R:=ℝ) |>.mpr h') turnUnit_pos)
  simp only [headings,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hp
  obtain ⟨⟨⟨h₀,h₁,h₂⟩,ha⟩,hb⟩ := hp.resolve_left (not_lt.mpr hle)
  let m := ((v.hi-18432+31)/32).toNat
  let n := ((v.lo-4096)/32).toNat
  have hm : m ≤ 2880 := by unfold m; omega
  have hu : n ≤ 2880 := by unfold n; omega
  obtain ⟨d,hd,hx,hy⟩ := center hn ho
  have hg := face_window hn ho
  have hh (k : ℕ) (hk : k ≤ 2880) : 0 ≤ (k:ℝ)*unit ∧ (k:ℝ)*unit ≤ π/2 :=
    ⟨mul_nonneg (Nat.cast_nonneg _) unit_pos.le,angle_limit hk⟩
  have ht (k : ℕ) (hk : k ≤ 2880) :
      0 ≤ cos (k*unit) ∧ 0 ≤ sin (k*unit) :=
    ⟨cos_nonneg_of_mem_Icc ⟨by linarith only [(hh k hk).1,pi_pos],(hh k hk).2⟩,
      sin_nonneg_of_nonneg_of_le_pi (hh k hk).1 (by linarith only [(hh k hk).2,pi_pos])⟩
  have pa := bandForm_lt hm hm le_rfl le_rfl ha
  have pb := bandForm_lt hu hu le_rfl le_rfl hb
  push_cast at pa pb
  have a₁ : (m:ℝ)*unit ≤ (face o).θ-direction o := by
    by_contra! hz
    have hs : 0 ≤ sin (m*unit-((face o).θ-direction o)) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith only [hz])
        (by linarith only [(hh m hm).2,hg.2,pi_pos])
    rw [sin_sub] at hs
    have hq := mul_nonneg (by linarith only [hd] : 0 ≤ d) hs
    nlinarith only [hq,pa,mul_le_mul_of_nonneg_right h.fits.2.1 (ht m hm).1,
      mul_le_mul_of_nonneg_right h.fits.2.2.1 (ht m hm).2,
      congrArg (fun x => x*cos (m*unit)) hy,congrArg (fun x => x*sin (m*unit)) hx]
  have a₂ : (face o).θ-direction o ≤ (n:ℝ)*unit := by
    by_contra! hz
    have hs : 0 ≤ sin ((face o).θ-direction o-n*unit) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith only [hz])
        (by linarith only [(hh n hu).1,hg.1,pi_pos])
    rw [sin_sub] at hs
    have hq := mul_nonneg (by linarith only [hd] : 0 ≤ d) hs
    nlinarith only [hq,pb,mul_le_mul_of_nonneg_right h.fits.2.2.2 (ht n hu).1,
      mul_le_mul_of_nonneg_right h.fits.1 (ht n hu).2,
      congrArg (fun x => x*cos (n*unit)) hy,congrArg (fun x => x*sin (n*unit)) hx]
  have i₁ : (v.hi:ℝ)-18432 ≤ 32*(m:ℝ) := by
    exact_mod_cast (show v.hi-18432 ≤ 32*(m:ℤ) by unfold m; omega)
  have i₂ : 32*(n:ℝ) ≤ v.lo-4096 := by
    exact_mod_cast (show 32*(n:ℤ) ≤ v.lo-4096 by unfold n; omega)
  have lower := h.lower
  have upper := h.upper
  unfold unit at a₁ a₂
  norm_num [tick,turnUnit] at lower upper ⊢
  constructor
  · linarith only [a₂,lower,mul_le_mul_of_nonneg_right i₂ pi_pos.le]
  · linarith only [a₁,upper,mul_le_mul_of_nonneg_right i₁ pi_pos.le]

structure Occupied (o : Square) (z : ℝ) : Prop where
  sector : tick 4096 ≤ direction o-z ∧ direction o-z ≤ tick 18432
  contains : ∀ i, i < 12 → o.inside ((pin i).place z)
  regions : ∃ i, i < frame.count ∧ Located (frame.item i) (face o) z

theorem occupy (hn : Normalized o) (ho : ¬Inner o) (hf : o.far ≤ R^2)
    (he : Focus chart Soft233.table (face o) z) : Occupied o z := by
  obtain ⟨i,hi,hr⟩ := cover recorded checked hn hf he
  have h := each_sound position_check i hi
  simp only [positioned,Bool.and_eq_true] at h
  exact ⟨orient hn ho hr h.1,fun k hk => guarded hr (each_sound h.2 k hk),i,hi,hr⟩

end
end ElevenPilot.Pressure.Seam
