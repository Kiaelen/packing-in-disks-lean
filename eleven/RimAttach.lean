module
public import RimStage
@[expose] public section

/-! ## From the central sign and the total budget to the extended profile -/
namespace ElevenPilot.Pressure.Rim
open Real Twelve StarterPanel Ledger
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

def joint (D : Ledger) (i : ℕ) := (D.hint i).plus+(D.hint i).minus

noncomputable section
variable {D T : Ledger} {i j : ℕ} {s k : Bool} {t w a b z : ℝ} {o : Square}

def sign (s : Bool) (t : ℝ) := if s then 0 ≤ t else t ≤ 0

theorem facts (hv : D.verify=true) (ht : |t| ≤ 1157/1000) (hi : D.frame.Fits t i) :
    level (D.leaf i).lo ≤ t ∧ level (D.leaf i).neg ≤ -t ∧
    tick (joint D i) ≤ phase R t+phase R (-t) := by
  rw [Ledger.verify,Bool.and_eq_true,Bool.and_eq_true] at hv
  have h := each_sound hv.1.2 i hi.1
  have he := (leaf_sound h ht hi).1
  refine ⟨he.low,he.neg,?_⟩
  let v := D.leaf i
  let z := max 0 (max v.lo v.neg)
  simp only [checkLeaf,Bool.and_eq_true] at h
  have h₁ : tick (D.hint i).plus ≤ phase R (level z) := Rebate.down_ok h.1.1.2
  have h₂ : tick (D.hint i).minus ≤ phase R (-level z) := by
    have hx := Rebate.down_ok h.1.2
    rwa [Int.cast_neg,neg_div] at hx
  have hm : level z=max 0 (max (level v.lo) (level v.neg)) := by
    unfold level z
    push_cast
    rw [←max_div_div_right (by positivity),←max_div_div_right (by positivity),zero_div]
  rw [joint,show ∀ a b, tick (a+b)=tick a+tick b by intros; simp [tick,add_mul]]
  apply (add_le_add h₁ h₂).trans
  rw [hm]
  exact jointPhase_min (by norm_num [R]) ht he.low he.neg

theorem equal_depth (hv : valid D T=true) : T.n=D.n := by
  rw [valid,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hv
  simp only [Ledger.n,hv.1.1]

theorem local_link (hv : valid D T=true) (hi : i < D.n) (s k : Bool) :
    (D.leaf i).lo=(T.leaf i).lo ∧ (D.leaf i).neg=(T.leaf i).neg ∧ link D T i s k=true := by
  rw [valid,Bool.and_eq_true,Bool.and_eq_true] at hv
  have h := each_sound hv.1.2 i hi
  simp only [glue,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1.1.1.1,h.1.1.1.1.2,?_⟩
  cases s <;> cases k <;> tauto

theorem produce (hd : D.verify=true) (hv : valid D T=true)
    (ht : |t| ≤ 1157/1000) (hi : D.frame.Fits t i)
    (ha : k=false → sign s t)
    (hb : tick (prev D T i s k)+phase R (-t) ≤ z)
    (hc : z+(tick (back D i k)+phase R t) ≤ tick 167840) :
    In (T.leaf i) s k t z := by
  obtain ⟨hl,hn,hh⟩ := facts hd ht hi
  obtain ⟨hx,hy,h⟩ := local_link hv hi.1 s k
  refine ⟨by rwa [←hx],by rwa [←hy],?_⟩
  simp only [link,decide_eq_true_eq] at h
  rcases h with h|h|⟨h₀,h⟩
  · have he := tick_mono h
    simp only [joint,tick,Int.cast_add] at he hh hb ⊢
    linarith only [he,hh,hb]
  · have he := mul_lt_mul_of_pos_right (Int.cast_lt (R:=ℝ) |>.mpr h) turnUnit_pos
    simp only [joint,tick,Int.cast_add] at hh hc hb ⊢
    push_cast at he
    norm_num at hc
    linarith only [hc,hb,hh,he]
  · have e := ha h₀
    have hm : 0 < ((if s then (D.leaf i).neg else (D.leaf i).lo:ℤ):ℝ) :=
      Int.cast_pos.mpr h
    unfold level at hl hn
    cases s <;> simp only [sign,Bool.false_eq_true,↓reduceIte] at hm e <;>
      linarith only [hm,e,hl,hn]

theorem advance (hd : D.verify=true) (hv : valid D T=true)
    (hc : T.Cleared T.depth 1 1)
    (ho : Normalized o) (oo : ¬Inner o) (hf : o.far ≤ R^2)
    (h₁ : Incoming o a t) (h₂ : Outgoing o b w)
    (hi : D.frame.Fits t i) (hj : D.frame.Fits w j)
    (hw : |w| ≤ 1157/1000) (hx : In (T.leaf i) s k t z) :
    tick (output (T.leaf j) s k)+phase R (-w) ≤ z+(b-a) := by
  obtain ⟨hl,hn,_⟩ := facts hd hw hj
  obtain ⟨h₃,h₄,_⟩ := local_link hv hj.1 s k
  have hy : Out (T.leaf j) s k w := ⟨by rwa [←h₃],by rwa [←h₄]⟩
  have h₅ : i < T.n := by rw [equal_depth hv]; exact hi.1
  have h₆ : j < T.n := by rw [equal_depth hv]; exact hj.1
  exact verified_step hv ho oo hf h₁ h₂ hx hy (by omega) (by omega) hc
    (by decide) (by decide) (from_root h₅) (from_root h₆)

end
end ElevenPilot.Pressure.Rim
