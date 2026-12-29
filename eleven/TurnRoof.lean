module
public import ElevenLoops
public import ElevenPhaseTrack
@[expose] public section

/-!
# One inner square and all eight outer squares

A forward and a backward profile meet at the separator halfway
around a complete circuit. If their paid angular demand exceeds
a full turn, the starting inner cell cannot occur.
-/
namespace ElevenPilot.Roof
open Real Twelve Twelve.Three StarterPanel
set_option maxHeartbeats 1500000
set_option maxRecDepth 2048

structure Row where
  b : ℤ
  c : ℤ
  f : ℕ
  g : ℕ
  r : ℕ

def slice (P : Panel) (a i : ℕ) : ℕ := a >>> (23 * P.n * i)

def test (P : Panel) (E : Rebate) (m : ℕ) (w : Cell) (z : Row) : Bool :=
  betaTest w z.b && betaTest (reflect w) z.c &&
  E.chain P m w z.b 3 (slice P z.f) &&
  E.chain P m (reflect w) z.c 4 (slice P z.g) &&
  P.step (slice P z.f 3) (slice P z.f 4) &&
  P.reverseCheck (slice P z.g 4) z.r &&
  Packed.check P.n (slice P z.f 4) z.r 552961

/-- Intersect a coordinate box with x ≥ y and x+y ≥ s. -/
def trim (w : Cell) (s : ℤ) : Cell :=
  let b := max w.b (s-w.c)
  ⟨max w.a b,b,w.c,min w.c w.d⟩

inductive Tree where
  | done (z : Row)
  | splitX (z : ℤ) (l r : Tree)
  | splitY (z : ℤ) (l r : Tree)

def verify (P : Panel) (E : Rebate) (m : ℕ) (s : ℤ) : Tree → Cell → Bool
  | .done z, w => test P E m (trim w s) z
  | .splitX z l r, w =>
    let v := trim w s
    verify P E m s l {v with c := z} && verify P E m s r {v with a := z}
  | .splitY z l r, w =>
    let v := trim w s
    verify P E m s l {v with d := z} && verify P E m s r {v with b := z}

noncomputable section
variable {P : Panel} {E : Rebate} {m : ℕ} {q t : Square}

structure Circuit (q t : Square) : Prop where
  start : Normalized q
  stop : Normalized t
  x : q.a = t.a
  y : q.b = t.b
  full : t.θ = q.θ+2*π

private theorem test_sound {w : Cell} {z : Row} (pv : P.Valid R)
    (ev : E.Valid P) (pa : arms P m = true)
    (h : Band q t 8) (e : Circuit q t) (hw : Fits w q)
    (v : test P E m w z = true) : False := by
  simp only [test,Bool.and_eq_true] at v
  obtain ⟨⟨⟨⟨⟨⟨hb,hc⟩,hf⟩,hg⟩,hs⟩,hr⟩,hp⟩ := v
  have ht : Fits w t := by unfold Fits; rw [←e.x,←e.y]; exact hw
  have hh := fits_mirror ht
  have hd : ∀ i, q.θ + degrees z.b ≤ direction (h.site i) :=
    fun i => (add_le_add_right (beta_sound e.start hw hb) _).trans (h.range i).1
  have he : ∀ i, direction (h.site i) + degrees z.c ≤ t.θ := by
    intro i
    have h₁ := beta_sound (norm_mirror e.stop) hh hc
    simp only [mirror,ElevenOuter.beta_neg] at h₁
    have h₂ := (h.range i).2
    change direction (h.site i) ≤ t.θ+ElevenOuter.beta t.a t.b at h₂
    linarith only [h₁,h₂]
  have gap := h.credited (k:=3) (j:=3) (d:=368641) pv ev pa hw hh hd he rfl hf hg hs hr hp
  rw [e.full] at gap
  unfold turnUnit at gap
  norm_num at gap
  linarith only [gap,pi_pos]

theorem trim_fit {w : Cell} {s : ℤ} (hf : Fits w q) (hn : Normalized q)
    (hs : (s:ℝ) ≤ 100000*(q.a+q.b)) : Fits (trim w s) q := by
  have hz := (le_abs_self q.b).trans hn.folded
  have hb : ((max w.b (s-w.c):ℤ):ℝ) ≤ 100000*q.b := by
    push_cast
    exact max_le hf.2.1 (by linarith only [hf.2.2.1,hs])
  unfold Fits trim
  push_cast at *
  exact ⟨max_le hf.1 (by linarith only [hb,hz]),hb,hf.2.2.1,
    le_min (by linarith only [hz,hf.2.2.1]) hf.2.2.2⟩

theorem verify_sound {w : Cell} {s : ℤ} {z : Tree} (pv : P.Valid R)
    (ev : E.Valid P) (pa : arms P m = true)
    (h : Band q t 8) (e : Circuit q t) (hw : Fits w q)
    (hs : (s:ℝ) ≤ 100000*(q.a+q.b)) (v : verify P E m s z w = true) : False := by
  induction z generalizing w with
  | done z => exact test_sound pv ev pa h e (trim_fit hw e.start hs) v
  | splitX r _ _ il ir =>
    have t := trim_fit hw e.start hs
    rw [verify,Bool.and_eq_true] at v
    rcases le_total (100000*q.a) (r:ℝ) with hl|hr
    · exact il (w:={trim w s with c:=r}) ⟨t.1,t.2.1,hl,t.2.2.2⟩ v.1
    · exact ir (w:={trim w s with a:=r}) ⟨hr,t.2⟩ v.2
  | splitY r _ _ il ir =>
    have t := trim_fit hw e.start hs
    rw [verify,Bool.and_eq_true] at v
    rcases le_total (100000*q.b) (r:ℝ) with hl|hr
    · exact il (w:={trim w s with d:=r}) ⟨t.1,t.2.1,t.2.2.1,hl⟩ v.1
    · exact ir (w:={trim w s with b:=r}) ⟨t.1,hr,t.2.2⟩ v.2

def cap (P : Panel) (E : Rebate) (m : ℕ) (x y : Tree) :=
  verify P E m 0 x ⟨65701,0,100000,100000⟩ &&
  verify P E m 110000 y ⟨55000,44299,65701,65701⟩

private theorem cap_right {x y : Tree} (pv : P.Valid R)
    (ev : E.Valid P) (pa : arms P m = true) (hc : cap P E m x y = true)
    (h : Band q t 8) (e : Circuit q t) (hy : 0 ≤ q.b) :
    q.a < 65701/100000 ∧ q.a+q.b < 11/10 := by
  rw [cap,Bool.and_eq_true] at hc
  have ha := e.start.large
  have hb := (le_abs_self _).trans e.start.folded
  have h₀ : q.a < 1 := by
    have z := h.left
    unfold Inner d2 at z
    nlinarith only [z,sq_nonneg q.b]
  have h₁ : q.a < 65701/100000 := by
    by_contra! hx
    refine verify_sound pv ev pa h e ?_ ?_ hc.1
    · unfold Fits
      norm_num
      repeat' first | constructor | linarith only [hy,hx,h₀,hb]
    · norm_num
      linarith only [ha,hy]
  refine ⟨h₁,?_⟩
  by_contra! hx
  refine verify_sound pv ev pa h e ?_ ?_ hc.2
  · unfold Fits
    norm_num
    repeat' first | constructor | linarith only [hx,h₁,hb]
  · norm_num
    linarith only [hx]

theorem cap_sound {x y : Tree} (pv : P.Valid R)
    (ev : E.Valid P) (pa : arms P m = true) (hc : cap P E m x y = true)
    (h : Band q (jump q 1) 8) (hq : Normalized q) :
    q.a < 65701/100000 ∧ q.a+|q.b| < 11/10 := by
  rcases le_total 0 q.b with hy|hy
  · rw [abs_of_nonneg hy]
    exact cap_right pv ev pa hc h
      ⟨hq,hq.jump _,rfl,rfl,by simp [jump]⟩ hy
  · rw [abs_of_nonpos hy]
    exact cap_right pv ev pa hc h.reflect
      ⟨norm_mirror (hq.jump _),norm_mirror hq,rfl,rfl,by simp [mirror,jump]⟩
      (neg_nonneg.mpr hy)

end
end ElevenPilot.Roof
