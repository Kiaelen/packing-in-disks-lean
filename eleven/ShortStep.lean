module
public import ShortShape
public import TurnExtras
@[expose] public section

/-!
# Local angular deductions

There are two alternatives for increasing an angular lower bound.
One checks the separating axes directly. The other reuses two verified
height profiles. Its initial center direction can be obtained either
from the square's center or from a previous two-sided split.
-/
namespace ElevenPilot.Short
open Real Twelve Twelve.Three Mesh StarterPanel GapPrice
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

def coversCell (w v : Cell) : Bool :=
  decide (w.a ≤ v.a ∧ w.b ≤ v.b ∧ v.c ≤ w.c ∧ v.d ≤ w.d)

def applies (p : Label) (w : Cell) (f : ℤ) :=
  coversCell p.w w && (decide (p.p.b ≤ f) || betaTest p.w p.p.b)

inductive Offer
  | jump
  | price (i j : ℕ)

def verifyOffer (o : Offer) (w v : Cell) (n : ℕ) (f b l z : ℤ) : Bool :=
  match o with
  | .jump => TurnJump.test w v l z
  | .price i j =>
    let p := book i
    let s := book j
    applies p w f && applies s (reflect v) b &&
    join P256.table (n/2) (n-n/2) p.p s.p z

def claim (o : Offer) (w v : Cell) (a : Limits) (n : ℕ)
    (wf wb vf vb : ℤ) (rev : Bool) (z : ℤ) : Bool :=
  if rev then verifyOffer o v w (8-n) vf wb (368640-a.u) z
  else verifyOffer o w v n wf vb a.l z

def check (o : Offer) (i : Place) (rev : Bool) (z : ℤ)
    (w : Chart) (f b : ℤ) : Bool :=
  match i with
  | .q => claim o w.q w.t w.qt 2 (-1440) (-1440) (-1440) (-1440) rev z
  | .t => claim o w.t w.u w.tu 3 (-1440) (-1440) f b rev z
  | .u => claim o w.u w.q w.uq 3 f b (-1440) (-1440) rev z

def improve (a : Limits) (rev : Bool) (z : ℤ) : Limits :=
  if rev then ⟨a.l,min a.u (368640-z)⟩ else ⟨max a.l z,a.u⟩

def renew (w : Chart) : Chart :=
  {w with qt:=close w.qt w.tu w.uq,tu:=close w.tu w.uq w.qt,uq:=close w.uq w.qt w.tu}

def step (w : Chart) (i : Place) (rev : Bool) (z : ℤ) : Chart :=
  renew <| match i with
  | .q => {w with qt := improve w.qt rev z}
  | .t => {w with tu := improve w.tu rev z}
  | .u => {w with uq := improve w.uq rev z}

def bump (w : Chart) (i : Place) : ℤ :=
  match i with
  | .q => w.qt.u+1
  | .t => w.tu.u+1
  | .u => w.uq.u+1

noncomputable section
variable {w v : Cell} {q t u : Square} {n : ℕ} {d f b : ℝ} {l z k j : ℤ}
  {o : Offer} {i : Place} {rev : Bool} {a : Limits} {c : Chart}

theorem covers_fit (h : coversCell w v=true) (hv : Fits v q) : Fits w q := by
  rw [coversCell,decide_eq_true_eq] at h
  obtain ⟨a,b,c,d⟩ := h
  exact ⟨(Int.cast_le.mpr a).trans hv.1,(Int.cast_le.mpr b).trans hv.2.1,
    hv.2.2.1.trans (Int.cast_le.mpr c),hv.2.2.2.trans (Int.cast_le.mpr d)⟩

theorem Path.offer (h : Path q t n d f b) (hn : 2 ≤ n ∧ n ≤ 6)
    (hw : Fits w q) (hv : Fits v t) (hf : degrees k ≤ f) (hb : degrees j ≤ b)
    (hl : (l:ℝ)*turnUnit ≤ d) (ho : verifyOffer o w v n k j l z = true) :
    (z:ℝ)*turnUnit ≤ d := by
  have hs : Fits w h.x := by simpa only [Fits,h.qx.1,h.qx.2] using hw
  have he : Fits v h.y := by simpa only [Fits,h.ty.1,h.ty.2] using hv
  rw [←h.gap] at hl ⊢
  cases o with
  | jump => exact TurnJump.test_sound ho hs he h.sep hl
  | price r s =>
    simp only [verifyOffer,applies,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ho
    obtain ⟨⟨⟨hw,hw'⟩,⟨hv,hv'⟩⟩,hh⟩ := ho
    have hx := covers_fit hw hs
    have hy := covers_fit hv (fits_mirror he)
    have h₁ : ∀ i, h.x.θ+degrees (book r).p.b ≤ direction (h.h.site i) := by
      intro i
      rcases hw' with h'|h'
      · exact (add_le_add_right ((degrees_mono h').trans hf) _).trans (h.left i)
      · exact (add_le_add_right (beta_sound h.nx hx h') _).trans (h.h.range i).1
    have h₂ : ∀ i, direction (h.h.site i)+degrees (book s).p.b ≤ h.y.θ := by
      intro i
      rcases hv' with h'|h'
      · exact (add_le_add_right (a:=direction (h.h.site i)) ((degrees_mono h').trans hb)).trans
          (h.right i)
      · have hn := beta_sound (norm_mirror h.ny) hy h'
        simp only [mirror,ElevenOuter.beta_neg] at hn
        have hm := (h.h.range i).2
        change direction _ ≤ h.y.θ+ElevenOuter.beta h.y.a h.y.b at hm
        linarith only [hn,hm]
    have h₃ := bake_join h.h hx hy h₁ h₂ P256.valid P256.rebate_ok P256.arms_ok
      (book_ok r) (book_ok s) (k:=n/2) (j:=n-n/2) (by omega) (by omega) (by omega)
      (by omega) (by omega) hh
    linarith only [h₃]

theorem claim_sound {f' b' : ℝ} {k' j' : ℤ}
    (h : Path q t n d f b') (hr : Path t q (8-n) (2*π-d) f' b) (hn : 2≤n ∧ n≤6)
    (hw : Fits w q) (hv : Fits v t)
    (hf : degrees k ≤ f) (hb : degrees j ≤ b)
    (hf' : degrees k' ≤ f') (hb' : degrees j' ≤ b')
    (ha : a.holds d) (hc : claim o w v a n k j k' j' rev z = true) :
    (improve a rev z).holds d := by
  cases rev
  · have he := h.offer hn hw hv hf hb' ha.1 hc
    refine ⟨?_,ha.2⟩
    simp only [improve,Bool.false_eq_true,↓reduceIte,Int.cast_max]
    rw [max_mul_of_nonneg _ _ turnUnit_pos.le]
    exact max_le ha.1 he
  · have hl : ((368640-a.u:ℤ):ℝ)*turnUnit ≤ 2*π-d := by
      push_cast
      linarith only [ha.2,circle]
    have he := hr.offer (by omega) hv hw hf' hb hl hc
    refine ⟨ha.1,?_⟩
    simp only [improve,↓reduceIte,Int.cast_min,Int.cast_sub]
    rw [min_mul_of_nonneg _ _ turnUnit_pos.le]
    refine le_min ha.2 ?_
    push_cast
    linarith only [he,circle]

theorem renew_sound (h : c.Contains q t u) : (renew c).Contains q t u := by
  obtain ⟨x,y,z,a,b,g⟩ := h
  exact ⟨x,y,z,close_ok a b g (by ring),close_ok b g a (by ring),close_ok g a b (by ring)⟩

theorem step_sound (a : Frame q t u f b) (h : c.Contains q t u)
    (hf : degrees k ≤ f) (hb : degrees j ≤ b)
    (he : check o i rev z c k j=true) : (step c i rev z).Contains q t u := by
  obtain ⟨x,y,v,r,s,t⟩ := h
  have hd := base_eq.le
  apply renew_sound
  cases i
  · exact ⟨x,y,v,claim_sound a.qt a.tq (by decide) x y hd hd hd hd r he,s,t⟩
  · exact ⟨x,y,v,r,claim_sound a.tu a.ut (by decide) y v hd hd hf hb s he,t⟩
  · exact ⟨x,y,v,r,s,claim_sound a.uq a.qu (by decide) v x hf hb hd hd t he⟩

theorem end_sound (a : Frame q t u f b) (h : c.Contains q t u)
    (hf : degrees k ≤ f) (hb : degrees j ≤ b)
    (he : check .jump i false (bump c i) c k j = true) : False := by
  have aux (w v y : Limits) (d : ℝ) (hw : w.holds d)
      (hc : (close (improve w false (w.u+1)) v y).holds d) : False := by
    have ht : w.u+1 ≤ w.u :=
      (le_max_right _ _).trans ((le_max_left _ _).trans
        ((Limits.proper hc).trans (min_le_left _ _)))
    omega
  have hh := step_sound a h hf hb he
  cases i
  · exact aux c.qt c.tu c.uq _ h.2.2.2.1 hh.2.2.2.1
  · exact aux c.tu c.uq c.qt _ h.2.2.2.2.1 hh.2.2.2.2.1
  · exact aux c.uq c.qt c.tu _ h.2.2.2.2.2 hh.2.2.2.2.2

end
end ElevenPilot.Short
