module
public import ElevenPhaseTrack
@[expose] public section

/-!
# Reusable angular gap prices

One row is certified once for a coordinate cell and a direction.
The first and last rows of each chain may be reused on many different
bands. The final step of the first chain leaves the common height credit
to the second chain.
-/
namespace ElevenPilot.GapPrice
open Real Twelve Twelve.Three StarterPanel
set_option maxHeartbeats 1500000
set_option maxRecDepth 2048

structure Profile where
  b : ℤ
  f : ℕ
  g : ℕ
  r : ℕ

def slice (P : Panel) (a i : ℕ) : ℕ := a >>> (23 * P.n * i)

def bake (P : Panel) (E : Rebate) (m K : ℕ) (w : Cell) (p : Profile) : Bool :=
  E.chain P m w p.b K (slice P p.f) &&
  each K fun i =>
    P.step (slice P p.f i) (slice P p.g i) &&
    P.reverseCheck (slice P p.f (i+1)) (slice P p.r i)

def build (P : Panel) (E : Rebate) (m K : ℕ) (w : Cell) (p : Profile) : Bool :=
  betaTest w p.b && bake P E m K w p

def join (P : Panel) (k j : ℕ) (p s : Profile) (d : ℤ) : Bool :=
  Packed.check P.n (slice P p.g (k-1)) (slice P s.r (j-1)) (d+184320)

noncomputable section
variable {q t : Square} {n k j K J m : ℕ} {P : Panel} {E : Rebate}
  {w v : Cell} {p s : Profile} {d : ℤ}

theorem each_of {u : ℕ → Bool} {a : ℕ} (hu : ∀ i, i < a → u i = true) :
    each a u = true := by
  have aux (j b : ℕ) : testRange (fun i => decide (a ≤ i) || u i) j b = true := by
    induction j generalizing b with
    | zero =>
      rw [testRange,Bool.or_eq_true,decide_eq_true_eq]
      exact (le_or_gt a b).imp_right (hu b)
    | succ j ih => rw [testRange,ih,ih,Bool.true_and]
  exact aux _ _

theorem each_mono {u : ℕ → Bool} {a b : ℕ} (ha : each a u = true) (hb : b ≤ a) :
    each b u = true := each_of fun i hi => each_sound ha i (hi.trans_le hb)

theorem bake_join (h : Band q t n)
    (hw : Fits w q) (hv : Fits v (mirror t))
    (hd : ∀ i, q.θ + degrees p.b ≤ direction (h.site i))
    (he : ∀ i, direction (h.site i) + degrees s.b ≤ t.θ)
    (pv : P.Valid R) (ev : E.Valid P) (pa : arms P m = true)
    (hp : bake P E m K w p = true) (hs : bake P E m J v s = true)
    (hn : k+j=n) (hk : 1 ≤ k) (hj : 1 ≤ j) (hk' : k ≤ K) (hj' : j ≤ J)
    (hjoin : join P k j p s d = true) : q.θ + (d:ℝ)*turnUnit ≤ t.θ := by
  rw [bake,Bool.and_eq_true,Rebate.chain,Bool.and_eq_true] at hp hs
  have step := each_sound hp.2 (k-1) (by omega)
  have rev := each_sound hs.2 (j-1) (by omega)
  rw [Bool.and_eq_true] at step rev
  refine h.credited (F:=slice P p.f) (G:=slice P s.f) (k:=k-1) (j:=j-1)
    pv ev pa hw hv hd he (by omega) ?_ ?_ step.1 rev.2 hjoin
  · rw [Rebate.chain,Bool.and_eq_true]
    refine ⟨hp.1.1,?_⟩
    exact each_mono hp.1.2 (by omega)
  · rw [Rebate.chain,Bool.and_eq_true]
    exact ⟨hs.1.1,each_mono hs.1.2 (by omega)⟩

theorem join_sound (h : Band q t n) (hq : Normalized q) (ht : Normalized t)
    (hw : Fits w q) (hv : Fits v (mirror t))
    (pv : P.Valid R) (ev : E.Valid P) (pa : arms P m = true)
    (hp : build P E m K w p = true) (hs : build P E m J v s = true)
    (hn : k+j=n) (hk : 1 ≤ k) (hj : 1 ≤ j) (hk' : k ≤ K) (hj' : j ≤ J)
    (hjoin : join P k j p s d = true) : q.θ + (d:ℝ)*turnUnit ≤ t.θ := by
  rw [build,Bool.and_eq_true] at hp hs
  have hd : ∀ i, q.θ + degrees p.b ≤ direction (h.site i) :=
    fun i => (add_le_add_right (beta_sound hq hw hp.1) _).trans (h.range i).1
  have he : ∀ i, direction (h.site i) + degrees s.b ≤ t.θ := by
    intro i
    have h₁ := beta_sound (norm_mirror ht) hv hs.1
    simp only [mirror,ElevenOuter.beta_neg] at h₁
    have h₂ := (h.range i).2
    change direction (h.site i) ≤ t.θ+ElevenOuter.beta t.a t.b at h₂
    linarith only [h₁,h₂]
  exact bake_join h hw hv hd he pv ev pa hp.2 hs.2 hn hk hj hk' hj' hjoin

end
end ElevenPilot.GapPrice
