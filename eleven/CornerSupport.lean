module
public import CornerBound

@[expose] public section
/-! ## Bounding the gap to a neighboring outer center by a tested corner -/
namespace ElevenPilot
open Twelve Real ElevenOuter
noncomputable section
set_option maxHeartbeats 2600000

private theorem shift_corner {X Y A B t α : ℝ} (ha : 0 < A)
    (h1 : A ≤ X*cos α+Y*sin α) (h2 : X*sin α-Y*cos α ≤ B)
    (h3 : 0 ≤ X*sin t-Y*cos t) (h4 : 0 ≤ α-t) (h5 : α-t ≤ π/2) :
    A ≤ X*cos t+Y*sin t ∧ X*sin t-Y*cos t ≤ B := by
  let u := X*cos t+Y*sin t
  let v := X*sin t-Y*cos t
  let U := X*cos α+Y*sin α
  let V := X*sin α-Y*cos α
  have e1 : U = u*cos (α-t)-v*sin (α-t) := by
    unfold U u v
    have c := cos_add t (α-t)
    have s := sin_add t (α-t)
    rw [add_sub_cancel] at c s
    linarith only [congrArg (fun z => X*z) c,congrArg (fun z => Y*z) s]
  have e2 : v = V*cos (α-t)-U*sin (α-t) := by
    unfold U v V
    have c := cos_sub α (α-t)
    have s := sin_sub α (α-t)
    rw [sub_sub_cancel] at c s
    linarith only [congrArg (fun z => Y*z) c,congrArg (fun z => X*z) s]
  have hs := sin_nonneg_of_nonneg_of_le_pi h4 (by linarith [pi_pos])
  have hc := cos_nonneg_of_mem_Icc (show α-t ∈ Set.Icc (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos],h5⟩)
  have hv : 0 ≤ v := h3
  have hU : 0 < U := ha.trans_le h1
  have hu : 0 ≤ u := by
    by_contra! hn
    linarith only [e1,mul_nonpos_of_nonpos_of_nonneg hn.le hc,mul_nonneg hv hs,hU]
  have hV : 0 ≤ V := by
    by_contra! hn
    have ht := cos_pos_of_mem_Ioo (show α-t ∈ Set.Ioo (-(π/2)) (π/2) from by
      refine ⟨by linarith [pi_pos],?_⟩
      by_contra! hh
      have he := le_antisymm h5 hh
      rw [he,cos_pi_div_two,sin_pi_div_two] at e1
      linarith only [e1,hv,hU])
    linarith only [e2,mul_neg_of_neg_of_pos hn ht,mul_nonneg hU.le hs,hv]
  change A ≤ U at h1
  change V ≤ B at h2
  change A ≤ u ∧ v ≤ B
  exact ⟨by linarith only [e1,h1,mul_nonneg hv hs,
    mul_le_mul_of_nonneg_left (cos_le_one (α-t)) hu],
    by linarith only [e2,h2,mul_nonneg hU.le hs,
    mul_le_mul_of_nonneg_left (cos_le_one (α-t)) hV]⟩

private theorem support_high {X Y A B t n : ℝ}
    (hu : 0 ≤ cos (t-n)) (hx : A ≤ X*cos t+Y*sin t)
    (hy : 0 ≤ X*sin t-Y*cos t) (hz : X*sin t-Y*cos t ≤ B) :
    A*cos (t-n)-B*|sin (t-n)| ≤ X*cos n+Y*sin n := by
  have he : X*cos n+Y*sin n =
      (X*cos t+Y*sin t)*cos (t-n)+(X*sin t-Y*cos t)*sin (t-n) := by
    have c := cos_sub t (t-n)
    have s := sin_sub t (t-n)
    rw [sub_sub_cancel] at c s
    linarith only [congrArg (fun z => X*z) c,congrArg (fun z => Y*z) s]
  have h0 := mul_le_mul_of_nonneg_left (neg_abs_le (sin (t-n))) hy
  have h1 := mul_le_mul_of_nonneg_right hz (abs_nonneg (sin (t-n)))
  linarith only [he,h0,h1,mul_le_mul_of_nonneg_right hx hu]

theorem corner_support {q o : Square} (hq : Normalized q) (ho : Normalized o)
    (iq : Inner q) (oo : ¬Inner o) (sep : ∀ z, q.inside z → ¬o.inside z)
    (ord : direction q ≤ direction o) {X Y α A B : ℝ}
    (hX : 1157/1000 ≤ X) (lX : q.a-1/2 ≤ X) (rX : X ≤ q.a+1/2)
    (hY : Y ≤ q.b+1/2) (hα : 0 ≤ α) (hα' : α ≤ π/4) (_hb : 0 ≤ B)
    (hU : A ≤ X*cos α+Y*sin α) (hV : X*sin α-Y*cos α ≤ B)
    (major : Majorant A B) : q.θ+α ≤ direction o := by
  by_contra! hn
  let t := direction o-q.θ
  have ha : 0 < A := by
    linarith only [major 1 0 (by norm_num) le_rfl (by norm_num)]
  have ht : beta q.a q.b ≤ t := by
    change q.θ+beta q.a q.b ≤ direction o at ord
    unfold t
    linarith only [ord]
  have gt : t < α := by unfold t; linarith only [hn]
  have hlo := (beta_limit hq).1
  have hl : -(π/2) < beta q.a q.b := by linarith [pi_pos]
  have hr : t < π/2 := by linarith [pi_pos]
  have ct := cos_pos_of_mem_Ioo (show t ∈ Set.Ioo (-(π/2)) (π/2) from ⟨hl.trans_le ht,hr⟩)
  obtain ⟨n,hn0,hn1,hn2⟩ := separator_constraints ho iq oo sep major
  change 0 < cos (t-n) at hn0
  change highSide q n < 1157/1000*cos (t-n) at hn1
  change highSide q n < A*cos (t-n)-B*|sin (t-n)| at hn2
  rcases le_total (X*tan t) (q.b+1/2) with h|h
  · have h1 : q.b/q.a ≤ tan t := by
      have z := strictMonoOn_tan.monotoneOn ⟨hl,ht.trans_lt hr⟩ ⟨hl.trans_le ht,hr⟩ ht
      rwa [beta,tan_arctan] at z
    have h2 : q.b-1/2 ≤ X*tan t := by
      apply le_trans _ (mul_le_mul_of_nonneg_left h1 (by linarith only [hX] : 0 ≤ X))
      rw [← mul_div_assoc,le_div_iff₀ hq.large]
      rcases le_total 0 q.b with hb|hb
      · linarith only [mul_le_mul_of_nonneg_right lX hb,(abs_le.mp hq.folded).2]
      · linarith only [mul_le_mul_of_nonpos_right rX hb,(abs_le.mp hq.folded).1]
    have hx := point_lower n lX rX h2 h
    have he : X*cos n+X*tan t*sin n=(X/cos t)*cos (t-n) := by
      rw [tan_eq_sin_div_cos,cos_sub t n]
      field_simp
    have hx' : 1157/1000 ≤ X/cos t := by
      rw [le_div_iff₀ ct]; linarith only [hX,cos_le_one t]
    linarith only [he,hx,hn1,mul_le_mul_of_nonneg_right hx' hn0.le]
  · have h1 := sin_nonneg_of_nonneg_of_le_pi hα (by linarith [pi_pos])
    have h2 := cos_nonneg_of_mem_Icc (show α ∈ Set.Icc (-(π/2)) (π/2) from
      ⟨by linarith [pi_pos],by linarith [pi_pos]⟩)
    have hy : 0 ≤ X*sin t-(q.b+1/2)*cos t := by
      rw [tan_eq_sin_div_cos,← mul_div_assoc,le_div_iff₀ ct] at h
      linarith only [h]
    obtain ⟨u,v⟩ := shift_corner (X:=X) (Y:=q.b+1/2) (t:=t) (α:=α) ha
      (by linarith only [hU,mul_le_mul_of_nonneg_right hY h1])
      (show X*sin α-(q.b+1/2)*cos α ≤ B by linarith only [hV,mul_le_mul_of_nonneg_right hY h2])
      hy (by linarith only [gt]) (by linarith only [hlo,ht,hα'])
    exact (not_le_of_gt hn2) ((support_high hn0.le u hy v).trans
      (point_lower n lX rX (by linarith) le_rfl))

end
end ElevenPilot
