module
public import ElevenRebate
public import ElevenBand
@[expose] public section

/-! ## Propagation retaining the gain from every interior height bin -/
namespace ElevenPilot
open Real Twelve Twelve.Three StarterPanel
namespace Rebate

/-- A plain step leaves the final credit to the reflected profile. -/
def advance (E : Rebate) (P : Panel) (A B : ℕ) : Bool :=
  each P.n fun j =>
    Packed.check P.n A (P.row (P.rev j)) (Packed.read B j-Packed.read E.gain j)

def chain (E : Rebate) (P : Panel) (m : ℕ) (w : Cell) (b : ℤ) (n : ℕ) (F : ℕ → ℕ) : Bool :=
  seed P m w b (F 0) && each n (fun i => E.advance P (F i) (F (i+1)))

noncomputable section

def Tracks (P : Panel) (A : ℕ) (x a h : ℝ) : Prop :=
  ∀ i, P.Fits h i →
    x+(Packed.read A i:ℝ)*turnUnit ≤ a+(phase R h-phase R (P.level i))

def Ends (P : Panel) (A : ℕ) (x a h : ℝ) : Prop :=
  ∀ i, P.Fits h i →
    x+(Packed.read A i:ℝ)*turnUnit+(phase R (-h)-phase R (P.level (P.rev i))) ≤ a

theorem start {P : Panel} {A : ℕ} {x a h : ℝ} (ha : P.Tracks A x a h) :
    Tracks P A x a h :=
  fun i hi => (ha i hi).trans (le_add_of_nonneg_right (sub_nonneg.mpr
    (phase_le (by norm_num [R]) hi.2.1)))

variable {P : Panel} {E : Rebate} {A B C : ℕ} {x y a b t w : ℝ} {q : Square}

private theorem live (ha : Tracks P A x a t) (pv : P.Valid R) (ev : E.Valid P)
    (hq : Normalized q) (oq : ¬Inner q) (hf : q.far ≤ R^2)
    (hi : Incoming q a t) (ho : Outgoing q b w) (ht : |t| ≤ 1157/1000)
    (j : ℕ) (hj : P.Fits w j) (d : ℤ)
    (hs : Packed.check P.n A (P.row (P.rev j)) d = true) :
    x+d*turnUnit+(phase R (-w)-phase R (P.level (P.rev j))) ≤ b := by
  obtain ⟨i,h⟩ := Panel.cover pv.bins ht
  have turn := TurnBound.apply
    (TurnBound.raise (pv.cost i (P.rev j) h.1 (Panel.rev_lt hj.1))
      (by norm_num [R]) (by norm_num [R])
      (ev.lower i h.1) (ev.lower _ (Panel.rev_lt hj.1)) h.2.1 hj.2.2)
    hq oq hf hi ho le_rfl le_rfl
  have hc := Packed.check_sound hs i h.1
  have hle : (d:ℝ) ≤ Packed.read A i + (Packed.read (P.row (P.rev j)) i:ℝ) := by
    exact_mod_cast hc
  linarith only [turn,ha i h,mul_le_mul_of_nonneg_right hle turnUnit_pos.le]

theorem Tracks.progress (ha : Tracks P A x a t) (pv : P.Valid R) (ev : E.Valid P)
    (hs : E.advance P A B = true)
    (hq : Normalized q) (oq : ¬Inner q) (hf : q.far ≤ R^2)
    (hi : Incoming q a t) (ho : Outgoing q b w) (ht : |t| ≤ 1157/1000) (hw : |w| ≤ 1157/1000) :
    Tracks P B x b w := by
  intro j hj
  have he := live ha pv ev hq oq hf hi ho ht j hj _ (each_sound hs j hj.1)
  rw [Int.cast_sub] at he
  linarith only [he,ev.credit _ _ hj hw]

theorem Tracks.finish (ha : Tracks P A x a t) (pv : P.Valid R) (ev : E.Valid P)
    (hs : P.step A B = true)
    (hq : Normalized q) (oq : ¬Inner q) (hf : q.far ≤ R^2)
    (hi : Incoming q a t) (ho : Outgoing q b w) (ht : |t| ≤ 1157/1000) :
    Ends P B x b w :=
  fun j hj => live ha pv ev hq oq hf hi ho ht j hj _ (each_sound hs j hj.1)

theorem Ends.join {d : ℤ} (ha : Ends P A x a t) (hb : Tracks P B (-y) (π-a) (-t))
    (hc : P.coherent = true) (ht : |t| ≤ 1157/1000)
    (hr : P.reverseCheck B C = true)
    (hs : Packed.check P.n A C (d+184320) = true) :
    x+(d:ℝ)*turnUnit ≤ y := by
  obtain ⟨i,h⟩ := Panel.cover hc ht
  have hh := Packed.check_sound hs i h.1
  have hn := of_decide_eq_true (each_sound hr i h.1)
  have hle : (d:ℝ)+184320 ≤ Packed.read A i + (Packed.read B (P.rev i):ℝ) := by
    exact_mod_cast hh.trans (add_le_add le_rfl hn)
  have hπ : 184320*turnUnit = π := by unfold turnUnit; ring
  linarith only [ha i h,hb _ h.flip,mul_le_mul_of_nonneg_right hle turnUnit_pos.le,hπ]

end
end Rebate

namespace Band
open Rebate
noncomputable section
variable {q t : Square} {n : ℕ} {P : Panel} {E : Rebate} {m : ℕ} {w : Cell} {b : ℤ} {F : ℕ → ℕ}

theorem approach (h : Band q t n)
    (pv : P.Valid R) (ev : E.Valid P) (pa : arms P m = true) (hw : Fits w q)
    (hs : seed P m w b (F 0) = true)
    (hd : ∀ i, q.θ + degrees b ≤ direction (h.site i))
    (k : ℕ) (hk : k < n)
    (st : ∀ i, i < k → E.advance P (F i) (F (i+1)) = true) :
    ∃ a s, Rebate.Tracks P (F k) q.θ a s ∧ Incoming (h.site ⟨k,hk⟩) a s ∧ |s| ≤ 1157/1000 := by
  induction k with
  | zero =>
    let i : Fin n := ⟨0,hk⟩
    obtain ⟨α,t,he⟩ := starter h.left (h.norm i) (h.outer i) (h.before i)
    have hl := seed_sound hs pa hw (h.norm i) (h.outer i) (h.far i) he (hd i)
    exact ⟨α,t,Rebate.start hl,he.enter,abs_le.mpr ⟨by linarith only [he.near],he.far⟩⟩
  | succ k ih =>
    let i : Fin n := ⟨k,by omega⟩
    let j : Fin n := ⟨k+1,hk⟩
    obtain ⟨α,t,he⟩ := h.split_line i j (by simp [i,j])
    obtain ⟨a,s,hl,hi,ht⟩ := ih (by omega) (fun l e => st l (by omega))
    exact ⟨α,t,hl.progress pv ev (st _ (Nat.lt_succ_self _)) (h.norm i) (h.outer i) (h.far i)
      hi he.exit ht he.height,he.enter,he.height⟩

theorem credited (h : Band q t n) {k j B C : ℕ} {v : Cell} {c d : ℤ} {G : ℕ → ℕ}
    (pv : P.Valid R) (ev : E.Valid P) (pa : arms P m = true)
    (hw : Fits w q) (hv : Fits v (mirror t))
    (hd : ∀ i, q.θ + degrees b ≤ direction (h.site i))
    (he : ∀ i, direction (h.site i) + degrees c ≤ t.θ)
    (hn : (k+1)+(j+1) = n)
    (pf : E.chain P m w b k F = true)
    (pg : E.chain P m v c (j+1) G = true)
    (stop : P.step (F k) B = true)
    (hr : P.reverseCheck (G (j+1)) C = true)
    (pair : Packed.check P.n B C (d+184320) = true) :
    q.θ + (d:ℝ)*turnUnit ≤ t.θ := by
  rw [Rebate.chain,Bool.and_eq_true] at pf pg
  let i : Fin n := ⟨k,by omega⟩
  let l : Fin n := ⟨k+1,by omega⟩
  obtain ⟨a,s,hs⟩ := h.split_line i l (by simp [i,l])
  obtain ⟨u,r,hl,hi,ht⟩ := h.approach (F:=F) pv ev pa hw pf.1 hd k (by omega) (each_sound pf.2)
  have ff := hl.finish pv ev stop (h.norm i) (h.outer i) (h.far i) hi hs.exit ht
  have hd' : ∀ i, (mirror t).θ+degrees c ≤ direction (h.reflect.site i) := by
    intro r
    change -t.θ+degrees c ≤ direction (mirror (h.site (Fin.rev r)))
    rw [direction_mirror]
    linarith only [he (Fin.rev r)]
  let p : Fin n := ⟨j,by omega⟩
  have ho : Outgoing (h.reflect.site p) (π-a) (-s) := by
    change Outgoing (mirror (h.site (Fin.rev p))) _ _
    rw [show Fin.rev p=l by apply Fin.ext; simp [p,l,Fin.rev]; omega]
    exact hs.enter.mirror
  obtain ⟨u',r',gg,hg,ht'⟩ := h.reflect.approach (F:=G) pv ev pa hv pg.1 hd' j (by omega)
    (fun i hi => each_sound pg.2 i (by omega))
  have gg' := gg.progress pv ev (each_sound pg.2 j (by omega)) (h.reflect.norm p)
    (h.reflect.outer p) (h.reflect.far p) hg ho ht' (by rw [abs_neg]; exact hs.height)
  exact ff.join (y:=t.θ) gg' pv.bins hs.height hr pair

end
end Band
end ElevenPilot
