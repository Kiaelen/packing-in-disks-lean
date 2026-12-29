module
public import BadgeStep
@[expose] public section

/-!
# Checking a refinement of a 224 angular chart

All branch endpoints are closed. Both the angular prices and the
separating-axis jumps were checked before they were used to clip
the chart. A successful leaf is either impossible or has one of the
three required face descriptions.
-/
namespace ElevenPilot.Badge
open Real Twelve Twelve.Three Mesh Front233 StarterPanel
open Short (Place halfChart alive alive_of tidy tidy_fit halves_chart)
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

inductive Script
  | stop
  | hit (i : Place)
  | tidy (sub : Script)
  | next (o : Offer) (i : Place) (rev : Bool) (z : ℤ) (sub : Script)
  | divide (i : Place) (y : Bool) (z : ℤ) (a b : Script)

def trim (w : Chart) : Chart := {w with q:=tidy w.q,t:=tidy w.t,u:=tidy w.u}

def cert : Script → Chart → Bool
  | .stop,w => !alive w || done w
  | .hit i,w => check .jump i false (bump w i) w (-1440) (-1440)
  | .tidy s,w => cert s (trim w)
  | .next o i r z s,w => check o i r z w (-1440) (-1440) && cert s (step w i r z)
  | .divide i y z a b,w =>
      cert a (halfChart w i y false z) && cert b (halfChart w i y true z)

def triple (i j k : ℕ) := Four.chart sheet Front224.prices i j k

def proper (d : Limits) : Bool := decide (d.l ≤ d.u)

def pairOK (i j : ℕ) (s : ℕ → Script) : Bool :=
  !proper (bounds sheet i j 0) ||
  each sheet.count fun k =>
    !proper (bounds sheet j k 0) ||
      let w := triple i j k
      !w.possible || done w || cert (s k) (trim w)

def rowOK (i : ℕ) (s : ℕ → ℕ → Script) : Bool :=
  each sheet.count (fun j => pairOK i j (s j))

noncomputable section
variable {q t u : Square} {w : Chart} {s : Script}

theorem trim_sound (a : Frame q t u) (h : w.Contains q t u) :
    (trim w).Contains q t u :=
  ⟨tidy_fit a.hq h.1,tidy_fit a.ht h.2.1,tidy_fit a.hu h.2.2.1,h.2.2.2⟩

theorem cert_sound (a : Frame q t u) (h : w.Contains q t u)
    (hc : cert s w = true) : Result q t u := by
  induction s generalizing w with
  | stop =>
    simp only [cert,alive_of h,Bool.not_true,Bool.false_or] at hc
    exact done_sound a.hq a.ht a.hu h hc
  | hit i => exact (end_sound (i:=i) a h hc).elim
  | tidy _ ih => exact ih (trim_sound a h) hc
  | next o i r z s ih =>
    rw [cert,Bool.and_eq_true] at hc
    exact ih (step_sound a h hc.1) hc.2
  | divide i y z x b l r =>
    rw [cert,Bool.and_eq_true] at hc
    rcases halves_chart h i y z with hw|hw
    · exact l hw hc.1
    · exact r hw hc.2

def Row (i : ℕ) := ∀ {q t u : Square} {j k : ℕ}, Frame q t u →
    j < sheet.count → k < sheet.count → (triple i j k).Contains q t u → Result q t u

theorem close_proper {x y z : Limits} (h : (close x y z).l ≤ (close x y z).u) :
    proper x = true := by
  rw [proper,decide_eq_true_eq]
  exact (le_max_left _ _).trans (h.trans (min_le_left _ _))

theorem row_sound {i : ℕ} {s : ℕ → ℕ → Script} (ho : rowOK i s = true) : Row i := by
  intro q t u j k a hj hk h
  have d := each_sound ho j hj
  have x := close_proper (Limits.proper h.2.2.2.1)
  have y := close_proper (Limits.proper h.2.2.2.2.1)
  change proper (bounds sheet i j 0) = true at x
  change proper (bounds sheet j k 0) = true at y
  simp only [pairOK,x,Bool.not_true,Bool.false_or] at d
  have e := each_sound d k hk
  simp only [y,Chart.live h,Bool.not_true,Bool.false_or,Bool.or_eq_true] at e
  rcases e with e|e
  · exact done_sound a.hq a.ht a.hu h e
  · exact cert_sound a (trim_sound a h) e

def Prefix (n : ℕ) : Prop := ∀ i, i < n → Row i

theorem start : Prefix 0 := by intro i hi; omega

theorem extend (n : ℕ) (r : Row n) (p : Prefix n) : Prefix (n+1) := by
  intro i hi
  rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with e|e
  · rwa [e]
  · exact p i e

theorem of_prefix (p : Prefix sheet.count) {O : Fin 8 → Square} {s : ℝ}
    (h : ThreeCore q t u O s 2 2 4) (hs : s ≤ R^2) :
    (∃ b c, Preferred q t u b c) ∨ ∃ b c, Preferred (mirror u) (mirror t) (mirror q) b c := by
  obtain ⟨i,j,k,hi,hj,hk,_,hw⟩ := Front224.frontier h hs
  exact (p i hi (frameOf h hs) hj hk hw).resolve_left (fun hh =>
    Pressure.no_priced224 h hs hh.1 hh.2)

end
end ElevenPilot.Badge
