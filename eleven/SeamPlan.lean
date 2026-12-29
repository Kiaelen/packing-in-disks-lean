module
public import SeamFrame
@[expose] public section

/-! # A finite cover of the two coordinates of a square at the seam

The wall is used only for coordinate cuts. Each surviving rectangle
carries an interval for the rotation of the square in the common frame.
The indices of the rectangles have no geometric meaning.
-/
namespace ElevenPilot.Pressure.Seam
open Real Twelve Twelve.Three StarterPanel
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

structure Region where
  box : Cell
  lo : ℤ
  hi : ℤ

inductive Plan where
  | atBox (i : ℕ)
  | wall
  | splitX (k : ℤ) (l r : Plan)
  | splitY (k : ℤ) (l r : Plan)

structure Chart where
  count : ℕ
  item : ℕ → Region
  plan : Plan

def start : Cell := ⟨0,0,165700,165700⟩

def dead (a b : ℤ) : Bool :=
  decide (0 ≤ a ∧ 0 ≤ b ∧ 221386685^2 <
    (1000*(a+50000))^2+(1000*(b+50000))^2)

def wraps (v w : Cell) : Bool :=
  decide (v.a ≤ w.a ∧ v.b ≤ w.b) &&
  (decide (w.c ≤ v.c) || dead v.c w.b) &&
  (decide (w.d ≤ v.d) || dead w.a v.d)

def follows (G : Chart) : Plan → Cell → Bool
  | .atBox i, w => decide (i < G.count) && wraps (G.item i).box w
  | .wall, w => dead w.a w.b
  | .splitX k l r, w => follows G l {w with c := k} && follows G r {w with a := k}
  | .splitY k l r, w => follows G l {w with d := k} && follows G r {w with b := k}

def Region.check (x : Region) (A : Atlas) (d : ℕ) : Bool :=
  ray A x.box true x.lo d 1 && ray A (swap x.box) false (75680-x.hi) d 1

noncomputable section
variable {o : Square} {z : ℝ} {a b : ℤ} {G : Chart} {v w : Cell} {P : Plan}
  {A : Atlas} {D : Ledger}

structure Located (v : Region) (o : Square) (z : ℝ) : Prop where
  fits : Fits v.box o
  lower : tick v.lo ≤ o.θ-z
  upper : o.θ-z ≤ tick v.hi

def Wall (o : Square) := (o.a+1/2)^2+(o.b+1/2)^2 ≤ R^2

theorem start_fits (hn : Normalized o) (hf : o.far ≤ R^2) :
    Fits start (face o) ∧ Wall (face o) := by
  obtain ⟨h₁,h₂,h₃⟩ := face_wall hn hf
  refine ⟨?_,h₃⟩
  unfold R at h₃
  norm_num [Fits,start]
  repeat' apply And.intro
  all_goals nlinarith only [h₁,h₂,h₃,sq_nonneg (face o).a,sq_nonneg (face o).b]

theorem dead_sound (ho : Wall o) (ha : (a:ℝ) ≤ 100000*o.a)
    (hb : (b:ℝ) ≤ 100000*o.b) (hc : dead a b = true) : False := by
  rw [dead,decide_eq_true_eq] at hc
  have h₁ : (0:ℝ) ≤ a := by exact_mod_cast hc.1
  have h₂ : (0:ℝ) ≤ b := by exact_mod_cast hc.2.1
  have h₃ : (221386685:ℝ)^2 < (1000*((a:ℝ)+50000))^2+(1000*((b:ℝ)+50000))^2 :=
    by exact_mod_cast hc.2.2
  have h₄ := pow_le_pow_left₀ (by linarith only [h₁] : 0 ≤ (a:ℝ)+50000)
    (show (a:ℝ)+50000 ≤ 100000*(o.a+1/2) by linarith only [ha]) 2
  have h₅ := pow_le_pow_left₀ (by linarith only [h₂] : 0 ≤ (b:ℝ)+50000)
    (show (b:ℝ)+50000 ≤ 100000*(o.b+1/2) by linarith only [hb]) 2
  unfold Wall R at ho
  linarith only [h₃,h₄,h₅,ho]

theorem wraps_sound (ho : Wall o) (hw : Fits w o) (h : wraps v w = true) :
    Fits v o := by
  simp only [wraps,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  refine ⟨(Int.cast_le.mpr h.1.1.1).trans hw.1,
    (Int.cast_le.mpr h.1.1.2).trans hw.2.1,?_,?_⟩
  · rcases h.1.2 with e|e
    · exact hw.2.2.1.trans (Int.cast_le.mpr e)
    · exact le_of_not_gt fun hh => dead_sound ho hh.le hw.2.1 e
  · rcases h.2 with e|e
    · exact hw.2.2.2.trans (Int.cast_le.mpr e)
    · exact le_of_not_gt fun hh => dead_sound ho hw.1 hh.le e

theorem follows_sound (ho : Wall o) (hw : Fits w o) (h : follows G P w = true) :
    ∃ i, i < G.count ∧ Fits (G.item i).box o := by
  induction P generalizing w with
  | atBox i =>
    rw [follows,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨i,h.1,wraps_sound ho hw h.2⟩
  | wall =>
    rw [follows] at h
    exact False.elim (dead_sound ho hw.1 hw.2.1 h)
  | splitX k l r il ir =>
    rw [follows,Bool.and_eq_true] at h
    rcases le_total (100000*o.a) (k:ℝ) with e|e
    · exact il (w:={w with c := k}) ⟨hw.1,hw.2.1,e,hw.2.2.2⟩ h.1
    · exact ir (w:={w with a := k}) ⟨e,hw.2.1,hw.2.2⟩ h.2
  | splitY k l r il ir =>
    rw [follows,Bool.and_eq_true] at h
    rcases le_total (100000*o.b) (k:ℝ) with e|e
    · exact il (w:={w with d := k}) ⟨hw.1,hw.2.1,hw.2.2.1,e⟩ h.1
    · exact ir (w:={w with b := k}) ⟨hw.1,e,hw.2.2⟩ h.2

def Valid (G : Chart) (A : Atlas) (d : ℕ) : Prop :=
  follows G G.plan start = true ∧ ∀ i, i < G.count → (G.item i).check A d = true

theorem cover (ha : A.verify D = true) (hv : Valid G A D.depth)
    (hn : Normalized o) (hf : o.far ≤ R^2) (he : Focus A D (face o) z) :
    ∃ i, i < G.count ∧ Located (G.item i) (face o) z := by
  obtain ⟨hw,ho⟩ := start_fits hn hf
  obtain ⟨i,hi,hbox⟩ := follows_sound ho hw hv.1
  have h := hv.2 i hi
  rw [Region.check,Bool.and_eq_true] at h
  exact ⟨i,hi,hbox,lower ha hbox he h.1,upper ha hbox he h.2⟩

end
end ElevenPilot.Pressure.Seam
