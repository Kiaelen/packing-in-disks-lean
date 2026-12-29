module
public import RimTrack
@[expose] public section

/-! ## Checking the two profile columns for each internal outer square -/
namespace ElevenPilot.Pressure.Rim.Track
open Real Twelve StarterPanel Ledger
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def lane (v : Rates) (D T : Ledger) (i : ℕ) (r : Route) (s : Side) : Bool :=
  !alive D T i r || decide (-100000000 ≤ v.lo ∧ v.get s ≤ price D T i r+(T.hint i).plus)

def check (A : ArrayRates) (D T : Ledger) (p : Point) (i : ℕ) : Bool :=
  let v := A.leaf D i
  decide (v.lo ≤ (D.leaf i).lo) && Rebate.down (D.leaf i).neg (T.hint i).plus &&
  lane v D T i (left p) (.left true) && lane v D T i (right p) .right

def recorded (A : ArrayRates) (D T : Ledger) (p : Point) :=
  each D.n (check A D T p) && A.nested D

noncomputable section
variable {D T : Ledger} {A : ArrayRates} {p : Point} {o : Square} {z a t : ℝ}
    {c : Twelve.Three.Cell} {l : ℤ} {i : ℕ} {r : Route} {s : Side}

theorem measured (ha : recorded A D T p=true) (hd : D.verify=true)
    (hi : D.frame.Fits t i) (ht : |t| ≤ 1157/1000)
    (hl : alive D T i r=true)
    (hc : tick (price D T i r)+phase R (-t) ≤ a-z)
    (hs : r=left p ∧ s=.left true ∨ r=right p ∧ s=.right) :
    -1 ≤ t ∧ Rim.Fits (A.leaf D i) s t (a-z) := by
  obtain ⟨h₁,h₂,_⟩ := facts hd ht hi
  rw [recorded,Bool.and_eq_true] at ha
  have g := each_sound ha.1 i hi.1
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at g
  have h₄ : lane (A.leaf D i) D T i r s=true := by
    rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact g.1.2
    · exact g.2
  simp only [lane,hl,Bool.not_true,Bool.false_or,decide_eq_true_eq] at h₄
  have h₅ := (level_mono g.1.1.1).trans h₁
  have h₆ := (Rebate.down_ok g.1.1.2).trans (phase_le (by norm_num [R]) h₂)
  refine ⟨?_,h₅,(tick_mono h₄.2).trans ?_⟩
  · have hv := (level_mono h₄.1).trans h₅
    norm_num [level] at hv
    exact hv
  · rw [show ∀ j k, tick (j+k)=tick j+tick k by intros; simp [tick,add_mul]]
    exact (add_le_add le_rfl h₆).trans hc

theorem lower (ha : recorded A D T p=true) (hd : D.verify=true)
    (hn : Normalized o) (ho : ¬Inner o) (he : View D T p o z)
    (hf : Twelve.Three.Fits c o) (h : ray A c (.left true) l D.depth 1=true) :
    tick l ≤ o.θ-z := by
  obtain ⟨i,a,t,hi,ht,hr,hs,hc⟩ := he.front
  obtain ⟨hl,hx⟩ := measured (s:=.left true) ha hd hi ht hs hc (.inl ⟨rfl,rfl⟩)
  have h₀ : i < D.n := hi.1
  have nested : A.nested D=true := (Bool.and_eq_true_iff.mp ha).2
  exact ray_ok nested hf hr (angle_limit hn ho hr hl) hx
    (by decide) (from_root h₀) (by omega) h

theorem upper (ha : recorded A D T p=true) (hd : D.verify=true)
    (hn : Normalized o) (ho : ¬Inner o) (he : View D T p o z)
    (hf : Twelve.Three.Fits c o) (h : ray A (reflect c) .right (-16480-l) D.depth 1=true) :
    o.θ-z ≤ tick l := by
  obtain ⟨i,a,t,hi,ht,hr,hs,hc⟩ := he.back
  obtain ⟨hl,hx⟩ := measured (s:=.right) ha hd hi ht hs hc (.inr ⟨rfl,rfl⟩)
  have h₀ : i < D.n := hi.1
  have ho' : ¬Inner (mirror o) := by simpa [mirror,Inner,d2] using ho
  have nested : A.nested D=true := (Bool.and_eq_true_iff.mp ha).2
  have e := ray_ok nested (fits_mirror hf) hr (angle_limit (norm_mirror hn) ho' hr hl)
    hx (by decide) (from_root h₀) (by omega) h
  simp only [mirror,tick,Int.cast_sub,Int.cast_neg] at e ⊢
  linarith only [e]

end
end ElevenPilot.Pressure.Rim.Track
