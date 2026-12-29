module
public import PulseInvoice
@[expose] public section

/-! ## Closed covers of the pivot plane -/
namespace ElevenPilot.Badge.Pulse
open Real Twelve Twelve.Three Pressure
set_option maxHeartbeats 2800000
set_option maxRecDepth 4096

def whole : Cell := ⟨70700,-106600,165700,106600⟩

def minRad (w : Cell) := max 0 (max w.b (-w.d))
def maxRad (w : Cell) := max (-w.b) w.d

def empty (w : Cell) : Bool :=
  decide (w.c < minRad w ∨ w.c^2+(maxRad w)^2 < 100000^2 ∨
    (0 ≤ w.a ∧ 221386685^2 < ((w.a+50000)*1000)^2+((minRad w+50000)*1000)^2))

def checkedSlab (w : Cell) (k : Window) : Bool :=
  let a := (w.a:ℚ)/100000
  let d := (w.d:ℚ)/100000
  let c := (w.c:ℚ)/100000
  decide (151/100 ≤ a ∧ c ≤ 1658/1000 ∧ -(3/10) ≤ (w.b:ℚ)/100000 ∧
    d ≤ 8/100 ∧ c ≤ k.P ∧ (d ≤ 0 ∨ c^2+d^2 ≤ k.P^2) ∧ k.P ≤ 1662/1000 ∧
    -(1/5) ≤ k.r ∧ k.r ≤ 6/100 ∧ d ≤ k.r*a ∧ d ≤ k.r*c)

def Clear (C : Court) (w : Cell) : Prop :=
  ∀ {q t u : Square} {b c : Bool} (h : Ridge q t u b c),
    C.Valid → Fits w (pivot h) → False

namespace Clear

variable {C : Court} {w : Cell} {k : Window} {f r : ℕ} {page : ℕ → ℕ}
    {vs : List Voucher} {q t u : Square} {b c : Bool}

theorem horizontal (m : ℤ)
    (left : Clear C ⟨w.a,w.b,m,w.d⟩) (right : Clear C ⟨m,w.b,w.c,w.d⟩) :
    Clear C w := by
  intro q t u b c h hv hw
  rcases le_total (100000*(pivot h).a) (m:ℝ) with hx|hx
  · exact left h hv ⟨hw.1,hw.2.1,hx,hw.2.2.2⟩
  · exact right h hv ⟨hx,hw.2⟩

theorem vertical (m : ℤ)
    (below : Clear C ⟨w.a,w.b,w.c,m⟩) (above : Clear C ⟨w.a,m,w.c,w.d⟩) :
    Clear C w := by
  intro q t u b c h hv hw
  rcases le_total (100000*(pivot h).b) (m:ℝ) with hy|hy
  · exact below h hv ⟨hw.1,hw.2.1,hw.2.2.1,hy⟩
  · exact above h hv ⟨hw.1,hy,hw.2.2⟩

theorem abs_range {o : Square} (hw : Fits w o) :
    (minRad w:ℝ) ≤ 100000*|o.b| ∧ 100000*|o.b| ≤ (maxRad w:ℝ) := by
  simp only [minRad,maxRad,Int.cast_max,Int.cast_neg,Int.cast_zero]
  have ha := hw.2.1
  have hb := hw.2.2.2
  refine ⟨max_le (by positivity) (max_le ?_ ?_),?_⟩
  · linarith only [ha,le_abs_self o.b]
  · linarith only [hb,neg_le_abs o.b]
  · rcases le_total 0 o.b with hg|hg
    · rw [abs_of_nonneg hg];exact hb.trans (le_max_right _ _)
    · rw [abs_of_nonpos hg];exact le_trans (by linarith only [ha]) (le_max_left _ _)

theorem void (ha : empty w = true) : Clear C w := by
  intro q t u b c h _ hw
  have hv := view h
  obtain ⟨hl,hu⟩ := abs_range hw
  have hp := (abs_nonneg _).trans hv.folded
  unfold empty at ha
  replace ha := of_decide_eq_true ha
  rcases ha with a|a|⟨a,z⟩
  · have hc : (w.c:ℝ) < minRad w := by exact_mod_cast a
    linarith only [hc,hl,hv.folded,hw.2.2.1]
  · have hc : (w.c:ℝ)^2+(maxRad w:ℝ)^2 < 100000^2 := by exact_mod_cast a
    have h₁ := pow_le_pow_left₀ (show 0 ≤ 100000*(pivot h).a by positivity) hw.2.2.1 2
    have h₂ := pow_le_pow_left₀ (show 0 ≤ 100000*|(pivot h).b| by positivity) hu 2
    rw [mul_pow,sq_abs] at h₂
    linarith only [hc,h₁,h₂,hv.outer]
  · have hx : 0 ≤ (w.a:ℝ) := by exact_mod_cast a
    have hy : 0 ≤ (minRad w:ℝ) := by unfold minRad;push_cast;exact le_max_left _ _
    have ht : (221386685:ℝ)^2 < (((w.a:ℝ)+50000)*1000)^2+
        (((minRad w:ℝ)+50000)*1000)^2 := by exact_mod_cast z
    have h₁ := pow_le_pow_left₀ (by linarith only [hx] : 0 ≤ (w.a:ℝ)+50000)
      (show (w.a:ℝ)+50000 ≤ 100000*((pivot h).a+1/2) by linarith only [hw.1]) 2
    have h₂ := pow_le_pow_left₀ (by linarith only [hy] : 0 ≤ (minRad w:ℝ)+50000)
      (show (minRad w:ℝ)+50000 ≤ 100000*(|(pivot h).b|+1/2) by linarith only [hl]) 2
    have hf := hv.far
    unfold StarterPanel.R at hf
    linarith only [ht,h₁,h₂,hf]

theorem slab {o : Square} (hw : Fits w o) (hs : checkedSlab w k = true) :
    Slab o.a o.b k.P k.r := by
  unfold checkedSlab at hs
  dsimp only at hs
  replace hs := of_decide_eq_true hs
  simp only [← Rat.cast_le (K:=ℝ),Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one,Rat.cast_mul,
    Rat.cast_div,Rat.cast_neg,Rat.cast_pow,Rat.cast_intCast,Rat.cast_add] at hs
  obtain ⟨ha,hc,hb,hd,hp,hr,hu,h₀,h₁,h₂,h₃⟩ := hs
  obtain ⟨hx,hy,hX,hY⟩ := hw
  refine ⟨by linarith only [hx,ha],by linarith only [hX,hc],
    by linarith only [hy,hb],by linarith only [hY,hd],
    by linarith only [hX,hp],?_,hu,h₀,h₁,?_⟩
  · rcases hr with hr|hr
    · left;linarith only [hr,hY]
    rcases le_total o.b 0 with hm|hm
    · exact .inl hm
    right
    linarith only [hr,pow_le_pow_left₀ (show 0 ≤ o.a by linarith only [ha,hx])
      (show o.a ≤ (w.c:ℝ)/100000 by linarith only [hX]) 2,
      pow_le_pow_left₀ hm (show o.b ≤ (w.d:ℝ)/100000 by linarith only [hY]) 2]
  · rcases le_total 0 (k.r:ℝ) with hm|hm
    · linarith only [hY,h₂,mul_le_mul_of_nonneg_left hx hm]
    · linarith only [hY,h₃,mul_le_mul_of_nonpos_left hX hm]

theorem sharp (hs : checkedSlab w k = true) (ha : C.audit w f r page = true)
    (hv : k.approved (C.bill f r) vs = true) : Clear C w := by
  intro q t u b c h ht hw
  exact Window.approved_ok (Court.audit_sound ht h hw ha) (slab hw hs) hv

theorem exhausted (hc : Clear C whole) (hv : C.Valid) (h : Ridge q t u b c) : False := by
  have hh := view h
  have hs := hh.far
  unfold StarterPanel.R at hs
  have hl := (abs_nonneg _).trans hh.folded
  have hr := abs_nonneg (pivot h).b
  have hf := hh.folded
  have hk := hh.outer
  have hu : |(pivot h).b| ≤ 1066/1000 := by
    nlinarith only [hs,hr,hf,mul_self_le_mul_self hr hf]
  apply hc h hv
  norm_num only [Fits,whole,Int.cast_ofNat,Int.cast_neg]
  refine ⟨?_,by linarith only [(abs_le.mp hu).1],?_,by linarith only [(abs_le.mp hu).2]⟩
  · have ht := pow_le_pow_left₀ hr hf 2
    rw [sq_abs] at ht
    nlinarith only [hk,ht,hl]
  · nlinarith only [hs,hr,sq_nonneg |(pivot h).b|]

end Clear
end ElevenPilot.Badge.Pulse
