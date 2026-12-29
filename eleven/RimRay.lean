module
public import RimRates
@[expose] public section

/-! ## Certified profile bounds projected onto a rectangle of centers -/
namespace ElevenPilot.Pressure.Rim
open Real Twelve Twelve.Three StarterPanel Ledger
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

def shade (c : Cell) : Cell := ⟨-c.c,c.b,-c.a,c.d⟩

def clear (x : Rates) (c : Cell) (s : Side) (p : ℤ) : Bool :=
  let z := p-x.get s
  decide (z ≤ -184320) ||
  exclude (shade c) x.lo (-5760) (min 5760 ((z+31)/32))

def ray (A : ArrayRates) (c : Cell) (s : Side) (p : ℤ) : ℕ → ℕ → Bool
  | 0,i => clear (A.atNode i) c s p
  | d+1,i => clear (A.atNode i) c s p ||
    (ray A c s p d (2*i) && ray A c s p d (2*i+1))

noncomputable section
variable {D T : Ledger} {A : ArrayRates} {i j d : ℕ} {s : Bool} {t a z : ℝ} {b : Side}
  {o : Square} {c : Cell} {p : ℤ} {x : Rates}

theorem angle_limit (hn : Normalized o) (ho : ¬Inner o) (hi : Incoming o a t)
    (ht : -1 ≤ t) : |a-o.θ| ≤ π := by
  have h : |a-direction o| ≤ 3*π/4 := by
    obtain ⟨d,hd,_,ho⟩ := normalized_depth hn ho
    by_contra! hc
    have hx := cos_le_cos_of_nonneg_of_le_pi (by positivity) hi.lift hc.le
    rw [cos_abs,show 3*π/4=π-π/4 by ring,cos_pi_sub,cos_pi_div_four] at hx
    have hs : 7/5 ≤ √2 := by nlinarith only [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),sqrt_nonneg 2]
    have hv := mul_le_mul_of_nonneg_left (show cos (a-direction o) ≤ -7/10 by
      linarith only [hx,hs]) (show 0 ≤ d by linarith only [hd])
    linarith only [hv,hd,ht,hi.support,ho a]
  have hh := beta_limit hn
  unfold direction at h
  rw [abs_le] at h ⊢
  constructor <;> linarith only [h.1,h.2,hh.1,hh.2]

theorem clear_ok (hf : Twelve.Three.Fits c o) (hi : Incoming o a t)
    (hl : |a-o.θ| ≤ π) (hx : Fits x b t (a-z))
    (h : clear x c b p=true) : tick p ≤ o.θ-z := by
  simp only [clear,Bool.or_eq_true,decide_eq_true_eq] at h
  have hr := hx.cost
  obtain ⟨ha,hb⟩ := abs_le.mp hl
  rcases h with h|h
  · have hh := tick_mono h
    unfold tick turnUnit at hr hh ⊢
    push_cast at hh
    linarith only [hr,hh,hb]
  by_contra! hn
  let q : Square := ⟨-o.a,o.b,0⟩
  have fit : Twelve.Three.Fits (shade c) q := by
    simp only [Three.Fits,shade,q,Int.cast_neg,mul_neg,neg_le_neg_iff]
    exact ⟨hf.2.2.1,hf.2.1,hf.1,hf.2.2.2⟩
  have upper : -(a-o.θ) ≤ degrees ((p-x.get b+31)/32) := by
    have hh : (p:ℝ)-x.get b ≤ 32*↑((p-x.get b+31)/32 : ℤ) := by
      exact_mod_cast (show p-x.get b ≤ 32*((p-x.get b+31)/32) by omega)
    unfold tick turnUnit at hr hn
    unfold degrees unit
    linarith only [hr,hn,mul_le_mul_of_nonneg_right hh pi_pos.le]
  apply exclude_sound (a := -(a-o.θ)) (h := -t) h fit
  · norm_num [q,degrees,unit]; linarith only [hb]
  · rw [show q.θ=0 by rfl,sub_zero]
    rcases min_choice (5760:ℤ) ((p-x.get b+31)/32) with e|e
    · rw [e,half]; linarith only [ha]
    · rwa [e]
  · simp only [q,sub_zero]; linarith only [hb]
  · simp only [q,sub_zero]; linarith only [ha]
  · rw [neg_neg]; exact hx.lower
  · rw [roof_eq]
    have hh := hi.support
    simp only [q,sub_zero,cos_neg,sin_neg,abs_neg,floorHeight,support] at hh ⊢
    linarith only [hh]

theorem ray_ok (ha : A.nested D=true) (hf : Twelve.Three.Fits c o)
    (hi : Incoming o a t) (hl : |a-o.θ| ≤ π) (hx : Fits (A.atNode j) b t (a-z))
    (h₁ : 0 < i) (hd : Descend d i j) (hj : j < 2*D.n)
    (h : ray A c b p d i=true) : tick p ≤ o.θ-z := by
  have small (k l : ℕ) (hk : 0 < k) (he : Descend l k j)
      (hz : clear (A.atNode k) c b p=true) : tick p ≤ o.θ-z :=
    clear_ok hf hi hl (pass ha hk he hj hx).2 hz
  induction d generalizing i with
  | zero => rw [ray] at h; exact small _ _ h₁ hd h
  | succ d ih =>
    simp only [ray,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with h|h
    · exact small _ _ h₁ hd h
    · rw [Descend] at hd
      rcases hd with h'|h'
      · exact ih (by omega) h' h.1
      · exact ih (by omega) h' h.2

theorem lower (ha : A.valid D T=true) (hd : D.verify=true)
    (hn : Normalized o) (ho : ¬Inner o) (he : EndView D T o z s)
    (hf : Twelve.Three.Fits c o) (h : ray A c (.left s) p D.depth 1=true) :
    tick p ≤ o.θ-z := by
  obtain ⟨i,a,t,hi,ht,hr,hs,hc⟩ := he.first
  obtain ⟨hx,hl⟩ := forward ha hd hi ht hs hc
  have h₀ : i < D.n := hi.1
  exact ray_ok (ArrayRates.nested_of_valid ha) hf hr (angle_limit hn ho hr hl) hx
    (by decide) (from_root h₀) (by omega) h

theorem upper (ha : A.valid D T=true) (hd : D.verify=true)
    (hn : Normalized o) (ho : ¬Inner o) (he : EndView D T o z s)
    (hf : Twelve.Three.Fits c o) (h : ray A (reflect c) .right (-16480-p) D.depth 1=true) :
    o.θ-z ≤ tick p := by
  obtain ⟨a,t,hl,hu,hi,hc⟩ := he.last
  have ht : |t| ≤ 1157/1000 := abs_le.mpr ⟨by linarith,hu⟩
  obtain ⟨i,hj⟩ := cover hd ht
  have hb := backward ha hd hj hl hu hc
  have h₀ : i < D.n := hj.1
  have ho' : ¬Inner (mirror o) := by simpa [mirror,Inner,d2] using ho
  have hx : Fits (A.leaf D i) .right t (a-(-z+tick 16480)) := by
    rw [show a-(-z+tick 16480)=a+z-tick 16480 by ring]
    exact hb
  have e := ray_ok (ArrayRates.nested_of_valid ha) (fits_mirror hf) hi (angle_limit (norm_mirror hn) ho' hi (by linarith))
    hx (by decide) (from_root h₀) (by omega) h
  simp only [mirror,tick,Int.cast_sub,Int.cast_neg] at e ⊢
  linarith only [e]

end
end ElevenPilot.Pressure.Rim
