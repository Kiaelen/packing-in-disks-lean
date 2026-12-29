module
public import ElevenCover
public import ElevenOrderData

@[expose] public section

/-!
# Eliminating long complementary chains with two inner boxes

The input boxes refer to the mirror of the first inner square and to the
second square itself. Exchanging them mirrors the entire configuration.
Only one row per inner box needs checking against the outer disk.
-/
namespace ElevenPilot
open Twelve Twelve.Three Real ElevenOuter
noncomputable section
set_option maxHeartbeats 1600000

def Bridge (w v : Cell) : Prop :=
  ∀ {q t a b : Square}, Normalized q → Normalized t → Normalized a → Normalized b →
    Inner q → Inner t → ¬Inner a → ¬Inner b →
    (∀ z, q.inside z → ¬t.inside z) →
    (∀ z, t.inside z → ¬a.inside z) →
    (∀ z, q.inside z → ¬b.inside z) →
    direction q ≤ direction t → direction t ≤ direction a → direction b ≤ direction q →
    Fits w (mirror q) → Fits v t →
    startpoint b + 2*π < endpoint a + 5*(40730*π/(1024*180))

theorem mirror_twice (q : Square) : mirror (mirror q) = q := by
  simp [mirror]

theorem inner_mirror (q : Square) : Inner (mirror q) ↔ Inner q := by
  simp only [Inner,d2,mirror,neg_sq]

theorem start_mirror (q : Square) : startpoint (mirror q) = -endpoint q := by
  simp [startpoint,mirror,lo,endpoint]
  ring

theorem Bridge.exchange {w v : Cell} (h : Bridge v w) : Bridge w v := by
  intro q t a b hq ht ha hb iq it oa ob qt ta qb h1 h2 h3 fw fv
  have eq : Fits v (mirror (mirror t)) := by rw [mirror_twice]; exact fv
  have sep (z) (hz : t.inside z) (gz : q.inside z) := qt z gz hz
  have g := h (norm_mirror ht) (norm_mirror hq) (norm_mirror hb) (norm_mirror ha)
    ((inner_mirror t).mpr it) ((inner_mirror q).mpr iq)
    (mt (inner_mirror b).mp ob) (mt (inner_mirror a).mp oa)
    (sep_mirror sep) (sep_mirror qb) (sep_mirror ta)
    (by rw [direction_mirror,direction_mirror]; exact neg_le_neg h1)
    (by rw [direction_mirror,direction_mirror]; exact neg_le_neg h3)
    (by rw [direction_mirror,direction_mirror]; exact neg_le_neg h2)
    eq fw
  rw [start_mirror,endpoint_mirror] at g
  linarith only [g]

theorem Bridge.cutA {w v : Cell} (x : ℤ)
    (h : Bridge (left w x) v) (g : Bridge (right w x) v) : Bridge w v := by
  intro q t a b hq ht ha hb iq it oa ob qt ta qb h1 h2 h3 fw fv
  rcases cutX fw x with f|f
  · exact h hq ht ha hb iq it oa ob qt ta qb h1 h2 h3 f fv
  · exact g hq ht ha hb iq it oa ob qt ta qb h1 h2 h3 f fv

theorem Bridge.cutB {w v : Cell} (y : ℤ)
    (h : Bridge (bottom w y) v) (g : Bridge (top w y) v) : Bridge w v := by
  intro q t a b hq ht ha hb iq it oa ob qt ta qb h1 h2 h3 fw fv
  rcases cutY fw y with f|f
  · exact h hq ht ha hb iq it oa ob qt ta qb h1 h2 h3 f fv
  · exact g hq ht ha hb iq it oa ob qt ta qb h1 h2 h3 f fv

def meets (w v : Cell) (i j : ℕ) : Bool :=
  narrowCell true w (original i) &&
  narrowCell true v (original j) &&
  frameBound (reflect (clipped i)) (clipped j)
    (negUpper i + negUpper j) (5156 - extent i - extent j)

theorem bridge_of_rows {w v : Cell} {i j : ℕ}
    (ri : validRow i) (rj : validRow j) (h : meets w v i j = true) : Bridge w v := by
  intro q t a b hq ht ha hb iq it oa ob qt ta qb h1 h2 h3 fw fv
  simp only [meets,Bool.and_eq_true] at h
  obtain ⟨⟨hL,hR⟩,he⟩ := h
  have hm := norm_mirror hq
  have im := (inner_mirror q).mpr iq
  obtain ⟨fq,bq,sq⟩ := ri hm im (narrow_sound (k:=true) hm im fw hL)
  obtain ⟨ft,bt,st⟩ := rj ht it (narrow_sound (k:=true) ht it fv hR)
  have sp := sq (norm_mirror hb) (mt (inner_mirror b).mp ob) (sep_mirror qb)
    (by rw [direction_mirror,direction_mirror]; exact neg_le_neg h3)
  have su := st ha oa ta h2
  have f := fits_mirror fq
  rw [mirror_twice] at f
  simp only [mirror,beta_neg] at bq
  have ord : degrees (negUpper i + negUpper j) ≤ t.θ - q.θ := by
    rw [degrees_add]
    unfold direction at h1
    linarith only [h1,bq,bt]
  have gap := frameBound_sound he f ft qt ord
  rw [degrees_sub,degrees_sub] at gap
  rw [endpoint_mirror] at sp
  simp only [mirror] at sp
  have hs : 2*π < degrees 5156 + 5*(40730*π/(1024*180)) := by
    unfold degrees unit
    push_cast
    linarith only [pi_pos]
  linarith only [gap,sp,su,hs]

inductive Pairs where
  | void
  | link (i j : ℕ)
  | swap (next : Pairs)
  | cutA (x : ℤ) (l r : Pairs)
  | cutB (y : ℤ) (b t : Pairs)

def checkPairs (R : ℕ → ℕ) (m : ℕ) (w v : Cell) : Pairs → Bool
  | .void => impossibleCell true w || impossibleCell true v
  | .link i j => decide (i < m ∧ j < m) && meets w v (R i) (R j)
  | .swap t => checkPairs R m v w t
  | .cutA x s t => checkPairs R m (left w x) v s && checkPairs R m (right w x) v t
  | .cutB y s t => checkPairs R m (bottom w y) v s && checkPairs R m (top w y) v t

theorem checkPairs_sound {R : ℕ → ℕ} {m : ℕ} (rows : goodRange R 0 m)
    {w v : Cell} (p : Pairs) (h : checkPairs R m w v p = true) : Bridge w v := by
  induction p generalizing w v with
  | void =>
    intro q t a b hq ht ha hb iq it oa ob qt ta qb h1 h2 h3 fw fv
    rw [checkPairs,Bool.or_eq_true] at h
    rcases h with h|h
    · exact (possible (k:=true) (norm_mirror hq) ((inner_mirror q).mpr iq) fw h).elim
    · exact (possible (k:=true) ht it fv h).elim
  | link i j =>
    rw [checkPairs,Bool.and_eq_true,decide_eq_true_eq] at h
    exact bridge_of_rows (rows _ (Nat.zero_le i) h.1.1) (rows _ (Nat.zero_le j) h.1.2) h.2
  | swap t ih => exact Bridge.exchange (ih h)
  | cutA x s t ih ij =>
    rw [checkPairs,Bool.and_eq_true] at h
    exact Bridge.cutA x (ih h.1) (ij h.2)
  | cutB y s t ih ij =>
    rw [checkPairs,Bool.and_eq_true] at h
    exact Bridge.cutB y (ih h.1) (ij h.2)

theorem bridge_conclusion (h : Bridge innerRoot innerRoot) : NoSeven := by
  intro q t a b hq ht ha hb iq it oa ob qt ta qb h1 h2 h3
  exact h hq ht ha hb iq it oa ob qt ta qb h1 h2 h3
    (inner_root (norm_mirror hq) ((inner_mirror q).mpr iq)) (inner_root ht it)

end
end ElevenPilot
