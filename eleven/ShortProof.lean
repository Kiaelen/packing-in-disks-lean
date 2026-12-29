module
public import ShortStep
public import TurnSums
@[expose] public section

/-!
# Exceptional charts for the short band

A refinement script can subdivide a spatial box, apply a separating
axis or path inequality, and split the available angle between the
last outer before and the first outer after the third inner square.
All leaves are tested with closed intervals.
-/
namespace ElevenPilot.Short
open Real Twelve Twelve.Three Mesh Front233 StarterPanel
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

inductive Script
  | stop
  | hit (i : Place)
  | tidy (sub : Script)
  | next (o : Offer) (i : Place) (rev : Bool) (z : ℤ) (sub : Script)
  | divide (i : Place) (y : Bool) (z : ℤ) (a b : Script)
  | phase (z : ℤ) (a b : Script)

def cert : Script → Chart → ℤ → ℤ → Bool
  | .stop,w,_,_ => !alive w
  | .hit i,w,k,j => check .jump i false (bump w i) w k j
  | .tidy s,w,k,j => cert s (shape w) k j
  | .next o i r z s,w,k,j =>
      check o i r z w k j && cert s (step w i r z) k j
  | .divide i y z a b,w,k,j =>
      cert a (halfChart w i y false z) k j && cert b (halfChart w i y true z) k j
  | .phase z a b,w,k,j => cert a w z j && cert b w k (1197-z)

def inspect (i j k : ℕ) (s : Script) : Bool :=
  let w := chart sheet i j k
  !w.possible || cert s (shape w) (-1440) (-1440)

def excess (i j k : ℕ) : ℤ :=
  (bounds sheet i j 0).l + Packed.read (starts j) k + Packed.read (ends i) k

def pairOK (i j : ℕ) (s : ℕ → Script) : Bool :=
  let w := (sheet.label i).w
  let v := (sheet.label (mate j)).w
  let a := bounds sheet i j 0
  let al := aligned w v a
  decide (a.u < a.l) ||
  (good w && al) ||
  Packed.check sheet.count (starts j) (ends i) (368641-a.l) ||
  (al && cap w && each sheet.count (fun k =>
    decide (368640 < excess i j k) || inspect i j k (s k)))

def rowOK (i : ℕ) (s : ℕ → ℕ → Script) : Bool :=
  signed (sheet.label i).w && each sheet.count (fun j => pairOK i j (s j))

noncomputable section
variable {q t u : Square} {f b : ℝ} {k j : ℤ} {w : Chart} {s : Script}

theorem cert_sound (a : Frame q t u f b) (hp : Poor q)
    (h : w.Contains q t u) (hf : degrees k ≤ f) (hb : degrees j ≤ b)
    (hc : cert s w k j = true) : False := by
  induction s generalizing w k j with
  | stop => simp only [cert,alive_of h,Bool.not_true,Bool.false_eq_true] at hc
  | hit i => exact end_sound (i:=i) a h hf hb hc
  | tidy _ ih => exact ih (shape_fit a hp h) hf hb hc
  | next o i r z _ ih =>
    rw [cert,Bool.and_eq_true] at hc
    exact ih (step_sound a h hf hb hc.1) hf hb hc.2
  | divide i y z _ _ l r =>
    rw [cert,Bool.and_eq_true] at hc
    rcases halves_chart h i y z with hw|hw
    · exact l hw hf hb hc.1
    · exact r hw hf hb hc.2
  | phase z _ _ l r =>
    rw [cert,Bool.and_eq_true] at hc
    rcases le_total (degrees z) f with hz|hz
    · exact l h hz hb hc.1
    · exact r h hf (by rw [degrees_sub]; linarith only [a.span,hz]) hc.2

section
variable {i j k : ℕ}

theorem price_sum (h : Priced sheet i j k q t u) : excess i j k ≤ 368640 := by
  have main : (bounds sheet i j 0).l+(bounds sheet j k 1).l+(bounds sheet k i 1).l ≤ 368640 := by
    apply (Int.cast_le (R:=ℝ)).mp
    apply (mul_le_mul_iff_left₀ turnUnit_pos).mp
    push_cast
    linarith only [circle,h.qt.1,h.tu.1,h.uq.1]
  have h₁ := each_sound (each_sound linked_ok j h.tloc.direct.bound) k h.uloc.direct.bound
  have h₂ := each_sound (each_sound linked_ok k h.uloc.direct.bound) i h.qloc.direct.bound
  simp only [decide_eq_true_eq] at h₁ h₂
  rw [excess,←h₁.1,←h₂.2]
  exact main

def Result (i j : ℕ) (q : Square) :=
  Ready (sheet.label i).w q ∧
  aligned (sheet.label i).w (sheet.label (mate j)).w (bounds sheet i j 0) = true

def Row (i : ℕ) := ∀ {q t u : Square} {f b : ℝ} {j k : ℕ},
    Frame q t u f b → Priced sheet i j k q t u → Result i j q

theorem row_sound {s : ℕ → ℕ → Script} (ho : rowOK i s=true) : Row i := by
  intro q t u f b j k a p
  rw [rowOK,Bool.and_eq_true] at ho
  have h := each_sound ho.2 j p.tloc.direct.bound
  simp only [pairOK,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  have total := price_sum p
  rcases h with ((e|⟨e,ha⟩)|e)|⟨⟨ha,he⟩,hc⟩
  · exact False.elim (not_lt.mpr (Limits.proper p.qt) e)
  · exact ⟨ready_of_good a.hq p.qloc.direct.cell ho.1 e,ha⟩
  · have hp := Packed.check_sound e k p.uloc.direct.bound
    unfold excess at total
    omega
  · refine ⟨?_,ha⟩
    by_contra hn
    have hp := poor_of a.hq p.qloc.direct.cell ho.1 he hn
    have hh := each_sound hc k p.uloc.direct.bound
    simp only [Bool.or_eq_true,decide_eq_true_eq,inspect,Chart.live p.enclosed,
      Bool.not_true,Bool.false_eq_true,false_or] at hh
    exact cert_sound a hp (shape_fit a hp p.enclosed)
      (base_eq.le.trans a.flo) (base_eq.le.trans a.blo) (hh.resolve_left (not_lt.mpr total))

def Prefix (n : ℕ) := ∀ i, i<n → Row i

theorem start : Prefix 0 := fun _ h => False.elim (Nat.not_lt_zero _ h)

theorem extend (n : ℕ) (a : Row n) (p : Prefix n) : Prefix (n+1) := by
  intro i hi
  rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with e|e
  · rwa [e]
  · exact p i e
end

theorem of_prefix (p : Prefix sheet.count) {O : Fin 8 → Square} {s : ℝ}
    (h : ThreeCore q t u O s 2 3 3) (hs : s ≤ R^2) :
    ∃ b c : Bool, Pressure.Tight (Pressure.face q b) ∧
      Pressure.Tight (Pressure.face (mirror t) c) ∧
      |t.θ-q.θ+Pressure.axis b+Pressure.axis c-π| ≤ π/4 := by
  let a := frameOf h hs
  obtain ⟨i,hi⟩ := covers cover_ok a.hq
  obtain ⟨j,hj⟩ := covers cover_ok a.ht
  obtain ⟨k,hk⟩ := covers cover_ok a.hu
  have hd := priced h hs Front233.valid hi hj hk
  obtain ⟨h₁,ha⟩ := p i hi.direct.bound a hd
  obtain ⟨h₂,_⟩ := p _ hj.reflected.bound a.flip hd.flip
  exact ⟨_,_,h₁,h₂,angle_of_aligned hi.direct.cell hj.reflected.cell h₁ h₂ hd.qt ha⟩

end
end ElevenPilot.Short
