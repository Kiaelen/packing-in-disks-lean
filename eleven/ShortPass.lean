module
public import ShortSector

@[expose] public section

/-! ## Checking all possible contact axes and all intervening angles

Each of eight lists starts with a six-bit length. A 72-bit interval
word supplies an angular width, two signs and a nonnegative multiplier.
A final partial interval is permitted to extend past the requested end.
-/
namespace ElevenPilot.Short
open Twelve Real
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192

def advance (u : ℕ) := u >>> (6+72*(u &&& 63))

def decode (s : Axis) (r : Bool) (u : ℕ) : Cut :=
  ⟨s,r,decide (u &&& 4096 ≠ 0),decide (u &&& 8192 ≠ 0),
    (u >>> 14) &&& 288230376151711743⟩

def next (a : ℤ) (u : ℕ) := a+((u &&& 4095:ℕ):ℤ)

def walk (P Q : Stamp) (bias : ℤ) (s : Axis) (r : Bool) (hi : ℤ) :
    ℕ → ℤ → ℕ → Bool
  | 0, a, _ => decide (hi≤a)
  | n+1, a, u =>
    let b := next a u
    let g := decode s r u
    decide (-5760≤a ∧ b≤8640 ∧ b-a≤2880) &&
      g.check P Q bias a b a && g.check P Q bias a b b &&
      walk P Q bias s r hi n b (u >>> 72)

def axisPass (P Q : Stamp) (bias : ℤ) (s : Axis) (r : Bool) (a b : ℤ) (u : ℕ) : Bool :=
  walk P Q bias s r b (u &&& 63) a (u >>> 6)

def pass (P Q : Stamp) (bias a : ℤ) (w : ℕ) : Bool :=
  let b := ((w &&& 65535:ℕ):ℤ)-32768
  let u0 := w >>> 16
  let u1 := advance u0
  let u2 := advance u1
  let u3 := advance u2
  let u4 := advance u3
  let u5 := advance u4
  let u6 := advance u5
  let u7 := advance u6
  decide (100000000*(P.body.peak P.price.raw + Q.body.peak Q.price.raw + 1000000*bias)
    ≤ 1000000*unit16 b) &&
  axisPass P Q bias east false a b u0 && axisPass P Q bias west false a b u1 &&
  axisPass P Q bias north false a b u2 && axisPass P Q bias south false a b u3 &&
  axisPass Q P bias east true a b u4 && axisPass Q P bias west true a b u5 &&
  axisPass Q P bias north true a b u6 && axisPass Q P bias south true a b u7

variable {P Q : Stamp} {q o : Square} {s : Axis} {r : Bool}
  {bias a b : ℤ} {u w : ℕ} {t : ℝ}

theorem walk_sound (hp : Enclosed P.body q) (hq : Enclosed Q.body o) (hw : wide o)
    (hs : s.Cardinal) (sep : s.blocked r q o t) (ha : degrees a ≤ t)
    (hb : t < degrees b) {n : ℕ} (h : walk P Q bias s r b n a u=true) :
    P.price.rate q+Q.price.rate o+(bias:ℝ)/10^8 ≤ t := by
  induction n generalizing a u with
  | zero =>
    rw [walk,decide_eq_true_eq] at h
    exact ((not_le.mpr hb) ((degrees_mono h).trans ha)).elim
  | succ n ih =>
    simp only [walk,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hl,hh,hn⟩,h1⟩,h2⟩,hnext⟩ := h
    rcases le_total (degrees (next a u)) t with ht|ht
    · exact ih ht hnext
    · exact cut_sound hp hq hw (g:=decode s r u) hs sep hl hh
        (show a ≤ next a u by unfold next;omega) hn ha ht h1 h2

theorem axis_sound (hp : Enclosed P.body q) (hq : Enclosed Q.body o) (hw : wide o)
    (hs : s.Cardinal) (sep : s.blocked r q o t) (ha : degrees a ≤ t) (hb : t < degrees b)
    (h : axisPass P Q bias s r a b u=true) :
    P.price.rate q+Q.price.rate o+(bias:ℝ)/10^8 ≤ t :=
  walk_sound hp hq hw hs sep ha hb h

theorem pass_sound (hp : Enclosed P.body q) (hq : Enclosed Q.body o)
    (hw : wide o) (hv : wide q) (sep : ∀ z, q.inside z → ¬o.inside z)
    (ha : degrees a ≤ o.θ-q.θ) (h : pass P Q bias a w=true) :
    P.price.rate q+Q.price.rate o+(bias:ℝ)/10^8 ≤ o.θ-q.θ := by
  simp only [pass,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨c,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩ := h
  let b := ((w &&& 65535:ℕ):ℤ)-32768
  rcases lt_or_ge (o.θ-q.θ) (degrees b) with hb|hb
  · rcases split_sat sep with h|h|h|h|h|h|h|h
    · exact axis_sound hp hq hw (by norm_num [Axis.Cardinal,east]) h ha hb h1
    · exact axis_sound hp hq hw (by norm_num [Axis.Cardinal,west]) h ha hb h2
    · exact axis_sound hp hq hw (by norm_num [Axis.Cardinal,north]) h ha hb h3
    · exact axis_sound hp hq hw (by norm_num [Axis.Cardinal,south]) h ha hb h4
    · rw [add_comm (P.price.rate q)]
      exact axis_sound hq hp hv (by norm_num [Axis.Cardinal,east]) h ha hb h5
    · rw [add_comm (P.price.rate q)]
      exact axis_sound hq hp hv (by norm_num [Axis.Cardinal,west]) h ha hb h6
    · rw [add_comm (P.price.rate q)]
      exact axis_sound hq hp hv (by norm_num [Axis.Cardinal,north]) h ha hb h7
    · rw [add_comm (P.price.rate q)]
      exact axis_sound hq hp hv (by norm_num [Axis.Cardinal,south]) h ha hb h8
  · change _ ≤ 1000000*unit16 b at c
    have v := Int.cast_le (R:=ℝ) |>.mpr c
    push_cast at v
    linarith only [v,hb,unit16_le b,Price.rate_bound hp P.price,Price.rate_bound hq Q.price]

end
end ElevenPilot.Short
