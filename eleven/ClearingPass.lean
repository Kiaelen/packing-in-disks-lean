module
public import ClearingBid
@[expose] public section

namespace ElevenPilot.Clearing
open Twelve Short
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

def traverse (P Q : Bid) (bias slope : ℤ) (s : Axis) (r : Bool) (hi : ℤ) :
    ℕ → ℤ → ℕ → Bool
  | 0, a, _ => decide (hi≤a)
  | n+1, a, u =>
    let b := next a u
    let g := decode s r u
    decide (-5760≤a ∧ b≤8640 ∧ b-a≤2880) &&
      accepts g P Q bias slope a b a && accepts g P Q bias slope a b b &&
      traverse P Q bias slope s r hi n b (u >>> 72)

def axisBudget (P Q : Bid) (bias slope : ℤ) (s : Axis) (r : Bool) (a b : ℤ) (u : ℕ) : Bool :=
  traverse P Q bias slope s r b (u &&& 63) a (u >>> 6)

def pass (P Q : Bid) (bias slope a b : ℤ) (w : ℕ) : Bool :=
  let u0 := w
  let u1 := advance u0
  let u2 := advance u1
  let u3 := advance u2
  let u4 := advance u3
  let u5 := advance u4
  let u6 := advance u5
  let u7 := advance u6
  axisBudget P Q bias slope east false a b u0 && axisBudget P Q bias slope west false a b u1 &&
  axisBudget P Q bias slope north false a b u2 && axisBudget P Q bias slope south false a b u3 &&
  axisBudget Q P bias slope east true a b u4 && axisBudget Q P bias slope west true a b u5 &&
  axisBudget Q P bias slope north true a b u6 && axisBudget Q P bias slope south true a b u7

variable {P Q : Bid} {q o : Square} {s : Axis} {r : Bool}
  {bias slope a b : ℤ} {u w : ℕ} {t : ℝ}

theorem traverse_sound (hp : Holds P.body q) (hq : Holds Q.body o) (hw : wide o)
    (hs : s.Cardinal) (sep : s.blocked r q o t) (ha : degrees a ≤ t)
    (hb : t < degrees b) {n : ℕ} (h : traverse P Q bias slope s r b n a u=true) :
    P.price.rate q+Q.price.rate o+(bias:ℝ)/10^8 ≤ (slope:ℝ)*t/10^8 := by
  induction n generalizing a u with
  | zero =>
    rw [traverse,decide_eq_true_eq] at h
    exact ((not_le.mpr hb) ((degrees_mono h).trans ha)).elim
  | succ n ih =>
    simp only [traverse,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hl,hh,hn⟩,h1⟩,h2⟩,hnext⟩ := h
    rcases le_total (degrees (next a u)) t with ht|ht
    · exact ih ht hnext
    · exact Clearing.cut_sound hp hq hw (g:=decode s r u) hs sep hl hh
        (show a ≤ next a u by unfold next;omega) hn ha ht h1 h2

theorem sector_bound (hp : Holds P.body q) (hq : Holds Q.body o) (hw : wide o)
    (hs : s.Cardinal) (sep : s.blocked r q o t) (ha : degrees a ≤ t) (hb : t < degrees b)
    (h : axisBudget P Q bias slope s r a b u=true) :
    P.price.rate q+Q.price.rate o+(bias:ℝ)/10^8 ≤ (slope:ℝ)*t/10^8 :=
  traverse_sound hp hq hw hs sep ha hb h

theorem pass_sound (hp : Holds P.body q) (hq : Holds Q.body o)
    (hw : wide o) (hv : wide q) (sep : ∀ z, q.inside z → ¬o.inside z)
    (ha : degrees a ≤ o.θ-q.θ) (hb : o.θ-q.θ < degrees b)
    (h : pass P Q bias slope a b w=true) :
    P.price.rate q+Q.price.rate o+(bias:ℝ)/10^8 ≤ (slope:ℝ)*(o.θ-q.θ)/10^8 := by
  simp only [pass,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩ := h
  rcases split_sat sep with h|h|h|h|h|h|h|h
  · exact sector_bound hp hq hw (by norm_num [Axis.Cardinal,east]) h ha hb h1
  · exact sector_bound hp hq hw (by norm_num [Axis.Cardinal,west]) h ha hb h2
  · exact sector_bound hp hq hw (by norm_num [Axis.Cardinal,north]) h ha hb h3
  · exact sector_bound hp hq hw (by norm_num [Axis.Cardinal,south]) h ha hb h4
  · rw [add_comm (P.price.rate q)]
    exact sector_bound hq hp hv (by norm_num [Axis.Cardinal,east]) h ha hb h5
  · rw [add_comm (P.price.rate q)]
    exact sector_bound hq hp hv (by norm_num [Axis.Cardinal,west]) h ha hb h6
  · rw [add_comm (P.price.rate q)]
    exact sector_bound hq hp hv (by norm_num [Axis.Cardinal,north]) h ha hb h7
  · rw [add_comm (P.price.rate q)]
    exact sector_bound hq hp hv (by norm_num [Axis.Cardinal,south]) h ha hb h8

end
end ElevenPilot.Clearing
