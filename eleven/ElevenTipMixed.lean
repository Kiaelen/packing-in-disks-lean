module
public import ElevenDirectional

@[expose] public section

/-!
# A complementary arc between an endpoint and a direction

This asymmetric bound charges one complete and one partial
outer arc to a pair of separated inner squares.
-/
namespace ElevenPilot.Mixed
open Twelve Twelve.Three Real ElevenOuter
noncomputable section
set_option maxHeartbeats 1600000

def ArcCut : Prop :=
  ∀ {q t a b : Square}, Normalized q → Normalized t → Normalized a → Normalized b →
    Inner q → Inner t → ¬Inner a → ¬Inner b →
    (∀ z, q.inside z → ¬t.inside z) →
    (∀ z, t.inside z → ¬a.inside z) →
    (∀ z, q.inside z → ¬b.inside z) →
    direction q ≤ direction t → direction t ≤ direction a → direction b ≤ direction q →
    startpoint b + π - 40730*π/(1024*180) < direction a

def Bridge (w v : Cell) : Prop :=
  ∀ {q t a b : Square}, Normalized q → Normalized t → Normalized a → Normalized b →
    Inner q → Inner t → ¬Inner a → ¬Inner b →
    (∀ z, q.inside z → ¬t.inside z) →
    (∀ z, t.inside z → ¬a.inside z) →
    (∀ z, q.inside z → ¬b.inside z) →
    direction q ≤ direction t → direction t ≤ direction a → direction b ≤ direction q →
    Fits w (mirror q) → Fits v t →
    startpoint b + π - 40730*π/(1024*180) < direction a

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

theorem Bridge.cutC {w v : Cell} (x : ℤ)
    (h : Bridge w (left v x)) (g : Bridge w (right v x)) : Bridge w v := by
  intro q t a b hq ht ha hb iq it oa ob qt ta qb h1 h2 h3 fw fv
  rcases cutX fv x with f|f
  · exact h hq ht ha hb iq it oa ob qt ta qb h1 h2 h3 fw f
  · exact g hq ht ha hb iq it oa ob qt ta qb h1 h2 h3 fw f

theorem Bridge.cutD {w v : Cell} (y : ℤ)
    (h : Bridge w (bottom v y)) (g : Bridge w (top v y)) : Bridge w v := by
  intro q t a b hq ht ha hb iq it oa ob qt ta qb h1 h2 h3 fw fv
  rcases cutY fv y with f|f
  · exact h hq ht ha hb iq it oa ob qt ta qb h1 h2 h3 fw f
  · exact g hq ht ha hb iq it oa ob qt ta qb h1 h2 h3 fw f

def meets (w v : Cell) (i j : ℕ) : Bool :=
  narrowCell true w (original i) &&
  narrowCell true v (original j) &&
  frameBound (reflect (clipped i)) (clipped j)
    (negUpper i + negUpper j) (4488 - extent i - extent j)

theorem bridge_of_rows {w v : Cell} {i j : ℕ}
    (ri : validRow i) (rj : Directional.validRow j) (h : meets w v i j = true) : Bridge w v := by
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
  have hs : π - 40730*π/(1024*180) < degrees 4488 := by
    unfold degrees unit
    push_cast
    linarith only [pi_pos]
  linarith only [gap,sp,su,hs]

inductive Pairs where
  | void
  | link (i j : ℕ)
  | cutA (x : ℤ) (l r : Pairs)
  | cutB (y : ℤ) (b t : Pairs)

  | cutC (x : ℤ) (l r : Pairs)
  | cutD (y : ℤ) (b t : Pairs)

def checkPairs (R T : ℕ → ℕ) (m n : ℕ) (w v : Cell) : Pairs → Bool
  | .void => impossibleCell true w || impossibleCell true v
  | .link i j => decide (i < m ∧ j < n) && meets w v (R i) (T j)
  | .cutA x s t => checkPairs R T m n (left w x) v s && checkPairs R T m n (right w x) v t
  | .cutB y s t => checkPairs R T m n (bottom w y) v s && checkPairs R T m n (top w y) v t

  | .cutC x s t => checkPairs R T m n w (left v x) s && checkPairs R T m n w (right v x) t
  | .cutD y s t => checkPairs R T m n w (bottom v y) s && checkPairs R T m n w (top v y) t

theorem checkPairs_sound {R T : ℕ → ℕ} {m n : ℕ} (rows : goodRange R 0 m)
    (other : Directional.goodRange T 0 n)
    {w v : Cell} (p : Pairs) (h : checkPairs R T m n w v p = true) : Bridge w v := by
  induction p generalizing w v with
  | void =>
    intro q t a b hq ht ha hb iq it oa ob qt ta qb h1 h2 h3 fw fv
    rw [checkPairs,Bool.or_eq_true] at h
    rcases h with h|h
    · exact (possible (k:=true) (norm_mirror hq) ((inner_mirror q).mpr iq) fw h).elim
    · exact (possible (k:=true) ht it fv h).elim
  | link i j =>
    rw [checkPairs,Bool.and_eq_true,decide_eq_true_eq] at h
    exact bridge_of_rows (rows _ (Nat.zero_le i) h.1.1) (other _ (Nat.zero_le j) h.1.2) h.2
  | cutA x s t ih ij =>
    rw [checkPairs,Bool.and_eq_true] at h
    exact Bridge.cutA x (ih h.1) (ij h.2)
  | cutB y s t ih ij =>
    rw [checkPairs,Bool.and_eq_true] at h
    exact Bridge.cutB y (ih h.1) (ij h.2)

  | cutC x s t ih ij =>
    rw [checkPairs,Bool.and_eq_true] at h
    exact Bridge.cutC x (ih h.1) (ij h.2)
  | cutD y s t ih ij =>
    rw [checkPairs,Bool.and_eq_true] at h
    exact Bridge.cutD y (ih h.1) (ij h.2)

theorem bridge_conclusion (h : Bridge innerRoot innerRoot) : ArcCut := by
  intro q t a b hq ht ha hb iq it oa ob qt ta qb h1 h2 h3
  exact h hq ht ha hb iq it oa ob qt ta qb h1 h2 h3
    (inner_root (norm_mirror hq) ((inner_mirror q).mpr iq)) (inner_root ht it)

end
end ElevenPilot.Mixed
