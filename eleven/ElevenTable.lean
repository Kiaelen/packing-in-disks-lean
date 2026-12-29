module
public import LaneTest
public import ElevenFrames

@[expose] public section

/-!
# Packed tables of necessary differences of frame angles

A row represents two lower bounds. In column y, the first lane
bounds the difference from this row to y, the second bounds its
negative. Both are biased by 32768. A pair with incompatible
bounds can be discarded. Nothing here assumes integrality of the
actual angles.
-/

namespace ElevenPilot.Path
open LaneTest
noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

structure Row where
  lo : ℕ
  neg : ℕ

abbrev Matrix := ℕ → Row

def Holds (r : Row) (i : ℕ) (d : ℝ) : Prop :=
  (atLane r.lo i:ℝ) ≤ 32768+d ∧ (atLane r.neg i:ℝ) ≤ 32768-d

def cleanRow (r : Row) (n : ℕ) := clean r.lo n && clean r.neg n

def emptyMask (r : Row) (n : ℕ) := flags r.lo r.neg 65537 n

theorem mask_false {r : Row} {i n : ℕ} {d : ℝ}
    (hc : cleanRow r n = true) (hi : i<n) (hd : Holds r i d)
    (h : (emptyMask r n).testBit (20*i+19)=true) : False := by
  obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp hc
  have e := flags_sound a b (by decide) hi h
  have f := Nat.cast_le (α:=ℝ) |>.mpr e
  push_cast at f
  linarith only [f,hd.1,hd.2]

def emptyRow (r : Row) (n : ℕ) : Bool :=
  cleanRow r n && LaneTest.full (emptyMask r n) n

theorem emptyRow_false {r : Row} {i n : ℕ} {d : ℝ}
    (hi : i<n) (hd : Holds r i d) (h : emptyRow r n=true) : False := by
  obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp h
  exact mask_false a hi hd (full_sound b hi)

def shortfall (a b : Row) (r : Row) (i n : ℕ) : ℕ :=
  emptyMask a n ||| emptyMask b n |||
  flags a.lo b.neg (98305-atLane r.neg i) n |||
  flags a.neg b.lo (98305-atLane r.lo i) n

private theorem strict_bound {x y z : ℕ} {d e : ℝ}
    (hx : (x:ℝ) ≤ 32768+d) (hy : (y:ℝ) ≤ 32768+e) (hz : (z:ℝ) ≤ 32768-(d+e))
    (h : 98305-z ≤ x+y) : False := by
  have hh := Nat.cast_le (α:=ℝ) |>.mpr (show 98305 ≤ x+y+z by omega)
  push_cast at hh
  linarith only [hh,hx,hy,hz]

private theorem shortfall_false {a b r : Row} {i k n : ℕ} {x y : ℝ}
    (ca : cleanRow a n=true) (cb : cleanRow b n=true) (hk : k<n)
    (ha : Holds a k x) (hb : Holds b k y) (hr : Holds r i (x-y))
    (h : (shortfall a b r i n).testBit (20*k+19)=true) : False := by
  simp only [shortfall,Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with ((h|h)|h)|h
  · exact mask_false ca hk ha h
  · exact mask_false cb hk hb h
  · have e := flags_sound ((Bool.and_eq_true _ _).mp ca).1
      ((Bool.and_eq_true _ _).mp cb).2 (Nat.sub_lt_of_lt (by decide)) hk h
    exact strict_bound ha.1 (show (atLane b.neg k:ℝ) ≤ 32768+(-y) by linarith only [hb.2])
      (show (atLane r.neg i:ℝ) ≤ 32768-(x+ -y) by linarith only [hr.2]) e
  · have e := flags_sound ((Bool.and_eq_true _ _).mp ca).2
      ((Bool.and_eq_true _ _).mp cb).1 (Nat.sub_lt_of_lt (by decide)) hk h
    exact strict_bound (show (atLane a.neg k:ℝ) ≤ 32768+(-x) by linarith only [ha.2]) hb.1
      (show (atLane r.lo i:ℝ) ≤ 32768-(-x+y) by linarith only [hr.1]) e

def triangle (a b r s : Row) (i n : ℕ) : Bool :=
  cleanRow a n && cleanRow b n &&
  decide (atLane s.lo i < 65536 ∧ atLane s.neg i < 65536) &&
  (let no := shortfall a b r i n
   (decide (atLane s.lo i ≤ atLane r.lo i) ||
    LaneTest.full (no ||| flags a.lo b.neg (atLane s.lo i+32768) n) n) &&
   (decide (atLane s.neg i ≤ atLane r.neg i) ||
    LaneTest.full (no ||| flags a.neg b.lo (atLane s.neg i+32768) n) n))

theorem triangle_sound {a b r s : Row} {i k n : ℕ} {x y : ℝ}
    (hk : k<n) (ha : Holds a k x) (hb : Holds b k y) (hr : Holds r i (x-y))
    (h : triangle a b r s i n=true) : Holds s i (x-y) := by
  simp only [triangle,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ca,cb⟩,cl,cu⟩,bl,bu⟩ := h
  have bad := shortfall_false ca cb hk ha hb hr
  obtain ⟨a1,a2⟩ := (Bool.and_eq_true _ _).mp ca
  obtain ⟨b1,b2⟩ := (Bool.and_eq_true _ _).mp cb
  constructor
  · rcases bl with bl|bl
    · exact (Nat.cast_le.mpr bl).trans hr.1
    have bf := full_sound bl hk
    rw [Nat.testBit_or,Bool.or_eq_true] at bf
    have e := flags_sound (target:=atLane s.lo i+32768) a1 b2 (by omega) hk (bf.resolve_left bad)
    have f := Nat.cast_le (α:=ℝ) |>.mpr e
    push_cast at f
    linarith only [f,ha.1,hb.2]
  · rcases bu with bu|bu
    · exact (Nat.cast_le.mpr bu).trans hr.2
    have bf := full_sound bu hk
    rw [Nat.testBit_or,Bool.or_eq_true] at bf
    have e := flags_sound (target:=atLane s.neg i+32768) a2 b1 (by omega) hk (bf.resolve_left bad)
    have f := Nat.cast_le (α:=ℝ) |>.mpr e
    push_cast at f
    linarith only [f,ha.2,hb.1]

end
end ElevenPilot.Path
