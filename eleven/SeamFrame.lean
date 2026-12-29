module
public import SeamRay
@[expose] public section

/-! # Normalization of the two separating directions -/
namespace ElevenPilot.Pressure.Seam
open Real Twelve Twelve.Three StarterPanel ElevenOuter Ledger
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

/-- Frame with center coordinates (x,-y), returned as (x,y). -/
def face (o : Square) : Square :=
  if o.b ≤ 0 then ⟨o.a,-o.b,o.θ⟩ else ⟨o.b,o.a,o.θ+π/2⟩

variable {o : Square} {a b r s : ℝ}

theorem within (hn : Normalized o) (ho : ¬Inner o)
    (hi : Incoming o a r) (hr : 0 ≤ r) : |a-direction o| ≤ π/2 := by
  obtain ⟨d,hd,_,hp⟩ := normalized_depth hn ho
  by_contra! h
  have ht := cos_le_cos_of_nonneg_of_le_pi (by positivity) hi.lift h.le
  rw [cos_pi_div_two,cos_abs] at ht
  linarith only [hr,hi.support,hp a,mul_nonpos_of_nonneg_of_nonpos
    (by linarith only [hd] : 0 ≤ d) ht]

theorem face_wall (hn : Normalized o) (hf : o.far ≤ R^2) :
    0 ≤ (face o).a ∧ 0 ≤ (face o).b ∧
    ((face o).a+1/2)^2 + ((face o).b+1/2)^2 ≤ R^2 := by
  simp only [Square.far,abs_of_pos hn.large] at hf
  unfold face
  split
  · next h =>
    rw [abs_of_nonpos h] at hf
    exact ⟨hn.large.le,neg_nonneg.mpr h,hf⟩
  · next h =>
    rw [abs_of_pos (not_le.mp h),add_comm] at hf
    exact ⟨(not_le.mp h).le,hn.large.le,hf⟩

theorem face_window (hn : Normalized o) (ho : ¬Inner o) :
    (face o).θ-π/2 ≤ direction o ∧ direction o ≤ (face o).θ := by
  have hh := beta_bounds hn.folded (le_of_not_gt ho)
  unfold direction face
  split
  · next h =>
    have h₀ : beta o.a o.b ≤ 0 := by
      have h₁ := arctan_nonneg.mpr (div_nonneg (neg_nonneg.mpr h) hn.large.le)
      rw [neg_div,arctan_neg] at h₁
      exact neg_nonneg.mp h₁
    dsimp
    constructor <;> linarith only [pi_pos,h₀,hh.1]
  · next h =>
    have h₀ : 0 ≤ beta o.a o.b := arctan_nonneg.mpr
      (div_nonneg (not_le.mp h).le hn.large.le)
    dsimp
    constructor <;> linarith only [pi_pos,h₀,hh.2]

theorem inbound (hi : Incoming o a r) :
    r ≤ support (face o).a (-(face o).b) (a-(face o).θ) := by
  have he := hi.support
  unfold floorHeight at he
  unfold face
  split
  · simpa only [neg_neg] using he
  · simp only [support,←sub_sub,cos_sub_pi_div_two,sin_sub_pi_div_two,abs_neg] at he ⊢
    linarith only [he]

theorem outbound (he : Outgoing o b s) :
    -s ≤ support (rev (face o)).a (-(rev (face o)).b) (π/2+(face o).θ-b) := by
  have hi := he.mirror.support
  simp only [floorHeight,mirror] at hi
  unfold face
  split
  · simp only [rev]
    rw [show π/2+o.θ-b=π-b- -o.θ-π/2 by ring]
    simp only [support,cos_sub_pi_div_two,sin_sub_pi_div_two,abs_neg] at hi ⊢
    linarith only [hi]
  · simp only [rev]
    rw [show π/2+(o.θ+π/2)-b=π-b- -o.θ by ring]
    exact hi

variable {D : Ledger} {A : Atlas} {q t : Square} {z w : ℝ}
theorem focus_of_band (hv : D.verify = true) (hc : D.Cleared D.depth 1 1)
    (ha : A.verify D = true) (hs : sweep A D.depth 1 1 = true)
    (h : Band t q 6)
    (ht : Lead (price D.terms) t z) (hq : Lead (price D.terms) (mirror q) w)
    (sum : π ≤ t.θ+z+((mirror q).θ+w)+tick 167840)
    (he : Divider (h.site 2) (h.site 3) a r) (hr : 0 ≤ r) :
    Focus A D (face (h.site 3)) (t.θ+z) := by
  have hv' := hv
  rw [Ledger.verify,Bool.and_eq_true,Bool.and_eq_true] at hv'
  obtain ⟨i,hi⟩ := Panel.cover hv'.1.1 he.height
  have d₁ := Ledger.three hv hc h ht he.exit he.height hi
  have e₁ : Outgoing (h.reflect.site 2) (π-a) (-r) := he.enter.mirror
  have d₂ := Ledger.three hv hc h.reflect hq e₁ (by rw [abs_neg]; exact he.height) hi.flip
  have hl := (Atlas.leaf ha hv he.height hi).2 (by linarith only [d₁,d₂,sum])
  have hl' : (A.get (D.n+i)).Fits r (a-(t.θ+z)) true :=
    ⟨hl.1,hl.2.1,hl.2.2.trans (by linarith only [d₁])⟩
  obtain ⟨b,s,dk⟩ := h.split_line 3 4 (by decide)
  have bb : |-s| ≤ 1157/1000 := by rw [abs_neg]; exact dk.height
  obtain ⟨j,hj⟩ := Panel.cover hv'.1.1 bb
  have e₂ : Outgoing (h.reflect.site 1) (π-b) (-s) := dk.enter.mirror
  have d₃ := Ledger.two hv hc h.reflect hq e₂ bb hj
  have hp := (Atlas.leaf ha hv bb hj).1
  have hp' : (A.get (D.n+j)).Fits (-s) (t.θ+z+tick 167840-b) false :=
    ⟨hp.1,hp.2.1,hp.2.2.trans (by linarith only [d₃,sum])⟩
  have hi' : i < D.n := hi.1
  have hj' : j < D.n := hj.1
  have hk := sweep_sound ha (h.norm 3) (h.outer 3) (h.far 3) he.enter dk.exit hr
    hl' hp' (by omega) (by omega) (by decide) (by decide) (from_root hi') (from_root hj') hs
  have hw := face_window (h.norm 3) (h.outer 3)
  have h₁ := abs_le.mp (within (h.norm 3) (h.outer 3) he.enter hr)
  have h₂ := abs_le.mp (within (h.reflect.norm 2) (h.reflect.outer 2)
    (show Incoming (h.reflect.site 2) (π-b) (-s) from dk.exit.mirror) hk.le)
  change - (π/2) ≤ π-b-direction (mirror (h.site 3)) ∧
      π-b-direction (mirror (h.site 3)) ≤ π/2 at h₂
  rw [direction_mirror] at h₂
  refine ⟨⟨i,_,_,_,hi',⟨?_,hr,inbound he.enter,hl'⟩,?_⟩,
    ⟨j,_,_,_,hj',⟨?_,hk.le,outbound dk.exit,hp'⟩,?_⟩⟩
  · rw [abs_le]; constructor <;> linarith only [pi_pos,h₁.1,h₁.2,hw.1,hw.2]
  · ring
  · rw [abs_le]; constructor <;> linarith only [pi_pos,h₂.1,h₂.2,hw.1,hw.2]
  · norm_num [tick,turnUnit]; ring

end
end ElevenPilot.Pressure.Seam
