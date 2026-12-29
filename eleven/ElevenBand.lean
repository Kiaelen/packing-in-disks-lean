module
public import ElevenSeed
public import ElevenGap
@[expose] public section

/-!
## Lower bounds along a lifted chain of outer squares

An interval of ordered outer centers may contain additional inner
centers. Only the two endpoint inner squares are used. A separator
between two consecutive outer centers splits the path into a prefix
and a reflected suffix. The signed heights on that separator cancel.
-/
namespace ElevenPilot
open Twelve Twelve.Three Real StarterPanel

def profile (P : Panel) (m : ℕ) (w : Cell) (b : ℤ) (k : ℕ) (F : ℕ → ℕ) : Bool :=
  seed P m w b (F 0) && each k (fun i => P.step (F i) (F (i+1)))

noncomputable section

structure Band (q t : Square) (n : ℕ) where
  site : Fin n → Square
  left : Inner q
  right : Inner t
  norm : ∀ i, Normalized (site i)
  outer : ∀ i, ¬Inner (site i)
  far : ∀ i, (site i).far ≤ R^2
  before : ∀ i z, q.inside z → ¬(site i).inside z
  after : ∀ i z, t.inside z → ¬(site i).inside z
  sep : ∀ i j, i ≠ j → ∀ z, (site i).inside z → ¬(site j).inside z
  ordered : Monotone (fun i => direction (site i))
  range : ∀ i, direction q ≤ direction (site i) ∧ direction (site i) ≤ direction t
  lap : direction t ≤ direction q+2*π

namespace Band

variable {q t : Square} {n : ℕ}

def reflect (h : Band q t n) : Band (mirror t) (mirror q) n where
  site i := mirror (h.site (Fin.rev i))
  left := by simpa [Inner,d2,mirror] using h.right
  right := by simpa [Inner,d2,mirror] using h.left
  norm i := norm_mirror (h.norm _)
  outer i := by simpa [Inner,d2,mirror] using h.outer (Fin.rev i)
  far i := by simpa only [Square.far,mirror,abs_neg] using h.far (Fin.rev i)
  before i := sep_mirror (h.after _)
  after i := sep_mirror (h.before _)
  sep i j ne := sep_mirror (h.sep _ _ (fun e => ne (Fin.rev_injective e)))
  ordered := by
    intro i j hij
    simp only [direction_mirror,neg_le_neg_iff]
    exact h.ordered (Fin.rev_le_rev.mpr hij)
  range := by
    intro i
    simp only [direction_mirror,neg_le_neg_iff]
    exact (h.range _).symm
  lap := by rw [direction_mirror,direction_mirror]; linarith only [h.lap]

theorem split_line (h : Band q t n) (i j : Fin n) (hij : i < j) :
    ∃ a s, Divider (h.site i) (h.site j) a s :=
  divider (h.norm i) (h.outer i) (h.norm j) (h.outer j)
    (h.sep i j hij.ne) (h.ordered hij.le)
    (by linarith only [(h.range j).2,(h.range i).1,h.lap])

theorem track (h : Band q t n) {P : Panel} {m : ℕ} {w : Cell} {b : ℤ} {F : ℕ → ℕ}
    (pv : P.Valid R) (pa : arms P m = true) (hw : Fits w q)
    (hs : seed P m w b (F 0) = true)
    (hd : ∀ i, q.θ + degrees b ≤ direction (h.site i))
    (k : ℕ) (hk : k < n)
    (st : ∀ i, i < k+1 → P.step (F i) (F (i+1)) = true)
    {a s : ℝ} (ho : Outgoing (h.site ⟨k,hk⟩) a s) :
    P.Tracks (F (k+1)) q.θ a s := by
  induction k generalizing a s with
  | zero =>
    let i : Fin n := ⟨0,hk⟩
    obtain ⟨α,t,he⟩ := starter h.left (h.norm i) (h.outer i) (h.before i)
    have hl := seed_sound hs pa hw (h.norm i) (h.outer i) (h.far i) he (hd i)
    exact hl.progress pv (st 0 (by decide)) (h.norm i) (h.outer i) (h.far i) he.enter ho
      (abs_le.mpr ⟨by linarith only [he.near],he.far⟩)
  | succ k ih =>
    let i : Fin n := ⟨k,by omega⟩
    let j : Fin n := ⟨k+1,hk⟩
    obtain ⟨α,t,he⟩ := h.split_line i j (by simp [i,j])
    have hl := ih (by omega) (fun i e => st i (by omega)) he.exit
    exact hl.progress pv (st _ (Nat.lt_succ_self _)) (h.norm j) (h.outer j) (h.far j)
      he.enter ho he.height

theorem bridge (h : Band q t n) {P : Panel} {m k j C : ℕ} {w v : Cell} {b c d : ℤ}
    {F G : ℕ → ℕ} (pv : P.Valid R) (pa : arms P m = true)
    (hw : Fits w q) (hv : Fits v (mirror t))
    (hd : ∀ i, q.θ + degrees b ≤ direction (h.site i))
    (he : ∀ i, direction (h.site i) + degrees c ≤ t.θ)
    (hn : (k+1)+(j+1) = n)
    (pf : profile P m w b (k+1) F = true)
    (pg : profile P m v c (j+1) G = true)
    (hr : P.reverseCheck (G (j+1)) C = true)
    (pair : Packed.check P.n (F (k+1)) C (d+184320) = true) :
    q.θ + (d:ℝ)*turnUnit ≤ t.θ := by
  rw [profile,Bool.and_eq_true] at pf pg
  let i : Fin n := ⟨k,by omega⟩
  let l : Fin n := ⟨k+1,by omega⟩
  obtain ⟨a,s,hs⟩ := h.split_line i l (by simp [i,l])
  have ff := h.track (F:=F) pv pa hw pf.1 hd k (by omega) (each_sound pf.2) hs.exit
  have hd' : ∀ i, (mirror t).θ+degrees c ≤ direction (h.reflect.site i) := by
    intro r
    change -t.θ+degrees c ≤ direction (mirror (h.site (Fin.rev r)))
    rw [direction_mirror]
    linarith only [he (Fin.rev r)]
  have ho : Outgoing (h.reflect.site ⟨j,by omega⟩) (π-a) (-s) := by
    change Outgoing (mirror (h.site (Fin.rev ⟨j,by omega⟩))) _ _
    rw [show Fin.rev (⟨j,by omega⟩ : Fin n)=l by apply Fin.ext; simp [l,Fin.rev]; omega]
    exact hs.enter.mirror
  have gg := h.reflect.track (F:=G) pv pa hv pg.1 hd' j (by omega) (each_sound pg.2) ho
  exact ff.join (y:=t.θ) gg pv.bins hs.height hr pair

theorem bridge_beta (h : Band q t n) {P : Panel} {m k j C : ℕ} {w v : Cell} {b c d : ℤ}
    {F G : ℕ → ℕ} (pv : P.Valid R) (pa : arms P m = true)
    (hq : Normalized q) (ht : Normalized t)
    (hw : Fits w q) (hv : Fits v (mirror t))
    (hb : betaTest w b = true) (hc : betaTest v c = true)
    (hn : (k+1)+(j+1) = n)
    (pf : profile P m w b (k+1) F = true)
    (pg : profile P m v c (j+1) G = true)
    (hr : P.reverseCheck (G (j+1)) C = true)
    (pair : Packed.check P.n (F (k+1)) C (d+184320) = true) :
    q.θ + (d:ℝ)*turnUnit ≤ t.θ := by
  refine h.bridge pv pa hw hv ?_ ?_ hn pf pg hr pair
  · intro i
    exact (add_le_add_right (beta_sound hq hw hb) _).trans (h.range i).1
  · intro i
    have hh := beta_sound (norm_mirror ht) hv hc
    simp only [mirror,ElevenOuter.beta_neg] at hh
    have ht' := (h.range i).2
    change direction (h.site i) ≤ t.θ + ElevenOuter.beta t.a t.b at ht'
    linarith only [hh,ht']

end Band
end
end ElevenPilot
