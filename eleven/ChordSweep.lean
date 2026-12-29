module
public import ChordQuadratic

@[expose] public section

/-! ## A complete interval sweep over the possible separating normals -/
namespace ElevenPilot.Chord
open Twelve Twelve.Three Real ElevenOuter ElevenPilot.Sep
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

def X (w : Cell) (s : ℕ) : ℤ := if s%2=1 then w.a+50000 else w.c-50000
def Y (w : Cell) (s : ℕ) : ℤ := if s/2=1 then w.b+50000 else w.d-50000
def small (w : Cell) : Bool := decide (w.c-w.a≤100000 ∧ w.d-w.b≤100000)

theorem corner {w : Cell} {q : Square} (f : Fits w q) (hw : small w=true) (s : ℕ) (n : ℝ) :
    projection (X w s/100000) (Y w s/100000) n ≤ highSide q n := by
  obtain ⟨a,b⟩ := of_decide_eq_true hw
  have c := Int.cast_le (R:=ℝ) |>.mpr a
  have d := Int.cast_le (R:=ℝ) |>.mpr b
  push_cast at c d
  unfold projection X Y
  apply point_lower
  all_goals split <;> push_cast <;> linarith only [c,d,f.1,f.2]

def piece (x y a b e l u : ℤ) (tip : Bool) (kind : ℕ) : Bool :=
  let h := height x y l
  let g := height x y u
  decide (-5760≤l ∧ u≤8640 ∧ l<u ∧ u-l≤2880) &&
    if kind=0 then decide (11570000000000<h ∧ 11570000000000<g)
    else if kind≤2 then
      let t := if kind=1 then (1550:ℤ) else 1655
      if u≤a then quad (a-l) h (a-u) g t
      else decide (b≤l) && quad (l-b) h (u-b) g t
    else
      let j := (kind:ℤ)-3
      tip && decide (-2880≤l-e ∧ u-e≤2880 ∧ 0≤j ∧ j≤3000) &&
        dualAt (l-e) h j && dualAt (u-e) g j

variable {q : Square} {a b e x y l u : ℤ} {n : ℝ} {tip : Bool}

theorem piece_sound {kind : ℕ}
    (f : projection (x/100000) (y/100000) n ≤ highSide q n)
    (P : Possible q (degrees a) (degrees b) n)
    (E : tip=true → degrees e-π/2≤n → Dual (highSide q n) n (degrees e))
    (nl : degrees l ≤ n) (nu : n ≤ degrees u) (ok : piece x y a b e l u tip kind=true) :
    False := by
  simp only [piece,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨ll,uu,d,w⟩,ok⟩ := ok
  have hl := height_bound x y l ll (by omega)
  have hu := height_bound x y u (by omega) uu
  have lt : degrees l < degrees u :=
    mul_lt_mul_of_pos_right (Int.cast_lt.mpr d) unit_pos
  have we := degrees_mono w
  rw [degrees_sub,quarter] at we
  obtain ⟨p,r,h⟩ := segment lt nl nu (by linarith only [we,pi_pos])
  split at ok
  · obtain ⟨a₁,a₂⟩ := of_decide_eq_true ok
    have f₁ := Int.cast_lt (R:=ℝ) |>.mpr a₁
    have f₂ := Int.cast_lt (R:=ℝ) |>.mpr a₂
    push_cast at f₁ f₂
    have xa : 1157/1000 < H x y l := by linarith only [f₁,hl]
    have xb : 1157/1000 < H x y u := by linarith only [f₂,hu]
    exact (not_lt_of_ge (f.trans P.flat)) (flat h xa xb)
  split at ok
  · have he : projection (x/100000) (y/100000) n=p*H x y l+r*H x y u := h.project _ _
    split at ok
    · next h₁ =>
      have h₂ := nu.trans (degrees_mono h₁)
      have rot := h.reverse (degrees a)
      rw [←degrees_sub,←degrees_sub] at rot
      exact quad_sound hl hu rot he f (sub_nonneg.mpr h₂)
        (by linarith only [P.lo]) (P.left h₂) ok
    · have pr := (Bool.and_eq_true _ _).mp ok
      have h₂ := (degrees_mono (of_decide_eq_true pr.1)).trans nl
      have rot := h.rotate (degrees b)
      rw [←degrees_sub,←degrees_sub] at rot
      exact quad_sound hl hu rot he f (sub_nonneg.mpr h₂)
        (by linarith only [P.hi]) (P.right h₂) pr.2
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨tt,el,eu,jl,ju⟩,t₁⟩,t₂⟩ := ok
    have h₁ := dualAt_sound el (by omega) jl hl t₁
    have h₂ := dualAt_sound (by omega) eu jl hu t₂
    rw [degrees_sub] at h₁ h₂
    have h₃ := degrees_mono el
    rw [minus_quarter,degrees_sub] at h₃
    have h₄ := Int.cast_nonneg (R:=ℝ) jl
    have h₅ := Int.cast_le (R:=ℝ) |>.mpr ju
    push_cast at h₄ h₅
    exact dual h (by push_cast; linarith only [h₄]) (by push_cast; linarith only [h₅]) f
      (E tt (by linarith only [h₃,nl])) h₁ h₂

def run (w : Cell) (a b e : ℤ) (tip : Bool) : ℕ → ℤ → ℕ → Bool
  | 0,k,_ => decide (b+2880≤k)
  | d+1,k,code =>
    if b+2880≤k then true else
      let u := k+Int.ofNat (code &&& 4095)
      let s := (code >>> 12) &&& 3
      let kind := (code >>> 14) &&& 4095
      piece (X w s) (Y w s) a b e k u tip kind &&
      run w a b e tip d u (code >>> 26)

theorem run_sound {w : Cell} {d code : ℕ} {k : ℤ}
    (f : Fits w q) (hw : small w=true) (P : Possible q (degrees a) (degrees b) n)
    (E : tip=true → degrees e-π/2≤n → Dual (highSide q n) n (degrees e))
    (nk : degrees k≤n) (endLt : n < degrees b+π/2)
    (ok : run w a b e tip d k code=true) : False := by
  have limit {i : ℤ} (h : b+2880 ≤ i) (e : degrees i≤n) : False := by
    have h₀ := degrees_mono h
    rw [degrees_add,quarter] at h₀
    exact (not_le_of_gt endLt) (h₀.trans e)
  induction d generalizing k code with
  | zero => simp only [run,decide_eq_true_eq] at ok; exact limit ok nk
  | succ d ih =>
    simp only [run] at ok
    split at ok
    · next ho => exact limit ho nk
    · have hh := (Bool.and_eq_true _ _).mp ok
      rcases le_total n (degrees (k+Int.ofNat (code &&& 4095))) with h|h
      · exact piece_sound (corner f hw _ n) P E nk h hh.1
      · exact ih h hh.2

def test (w : Cell) (a b e : ℤ) (tip : Bool) (code : ℕ) : Bool :=
  small w && decide (-1440≤a ∧ b≤4320) && run w a b e tip 24 (a-2880) code

theorem test_sound {w : Cell} {o : Square} {code : ℕ}
    (ho : Normalized o) (iq : Inner q) (oo : ¬Inner o)
    (sep : ∀ z, q.inside z → ¬o.inside z) (fw : Fits w q)
    (lo : degrees a ≤ direction o-q.θ) (hi : direction o-q.θ < degrees b)
    (he : tip=true → endpoint o-q.θ≤degrees e)
    (ok : test w a b e tip code=true) : False := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hw,ha,hb⟩,ok⟩ := ok
  have hx := degrees_mono ha
  have hy := degrees_mono hb
  rw [degrees_neg,eighth] at hx
  rw [show degrees 4320 = 3*π/4 by unfold degrees; push_cast; linarith only [angle_unit]] at hy
  obtain ⟨n,p,d⟩ := possible ho iq oo sep hx hy lo hi
  refine run_sound fw hw p (fun h => d _ (he h)) ?_ ?_ ok
  · rw [degrees_sub,quarter];exact p.lo
  · exact p.hi

end
end ElevenPilot.Chord
