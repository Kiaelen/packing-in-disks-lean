module
public import ElevenBands
@[expose] public section

/-!
# A dual certificate for two intersecting chains of outer squares

Both six-square paths traversing a 224 configuration use the central
four-square block. The first square of this block has two incoming
separators but a common outgoing one. Averaging the two incoming
bounds before passing through the second square preserves their
correlation. The same construction is used backwards.
-/
namespace ElevenPilot.Pressure
open Twelve Real StarterPanel
noncomputable section
set_option maxHeartbeats 1500000

structure Rates where
  one : ℝ
  two : ℝ
  three : ℝ
  four : ℝ

/-- Four inequalities for a single turn. The fourth one combines the
two path lengths reaching a common separating line. -/
structure Step (f : ℝ → ℝ) (t a b : ℝ) (x y : Rates) : Prop where
  first : -1/2 < t → y.one ≤ -f t+(b-a)
  second : y.two ≤ x.one+(b-a)
  third : y.three ≤ x.two+(b-a)
  last : y.four ≤ (x.one+x.three)/2+(b-a)

/-- The active rates at a height need not be unique at a boundary. -/
structure Scheme (f : ℝ → ℝ) (target : ℝ) where
  active : ℝ → Rates → Prop
  cover : ∀ h : ℝ, |h| ≤ 1157/1000 → ∃ x y,
    active h x ∧ active (-h) y ∧ target ≤ x.four+y.four
  step : ∀ {q : Square} {t w a b : ℝ} {x y : Rates},
    Normalized q → ¬Inner q → q.far ≤ R^2 → Incoming q a t → Outgoing q b w →
    active t x → active w y → Step f t a b x y

/-- Starting a branch at a specific inner square. -/
def Lead (f : ℝ → ℝ) (q : Square) (z : ℝ) : Prop :=
  ∀ {o : Square} {a h : ℝ}, Normalized o → ¬Inner o → o.far ≤ R^2 →
    Starter q o a h → direction q ≤ direction o → q.θ+z ≤ a+f h

variable {f : ℝ → ℝ} {target : ℝ} {q t u : Square}

theorem Scheme.corner (S : Scheme f target) (h : Band t q 6)
    {a v z : ℝ} {x : Rates} (ht : Lead f t z)
    (exit : Outgoing (h.site 2) a v) (hx : S.active v x) :
    t.θ+z+x.three ≤ a := by
  obtain ⟨b₀,t₀,ini⟩ := starter h.left (h.norm 0) (h.outer 0) (h.before 0)
  obtain ⟨b₁,t₁,p⟩ := h.split_line 0 1 (by decide)
  obtain ⟨b₂,t₂,r⟩ := h.split_line 1 2 (by decide)
  obtain ⟨m₀,_,hm₀,_⟩ := S.cover t₀ (abs_le.mpr ⟨by linarith only [ini.near],ini.far⟩)
  obtain ⟨m₁,_,hm₁,_⟩ := S.cover t₁ p.height
  obtain ⟨m₂,_,hm₂,_⟩ := S.cover t₂ r.height
  have st := ht (h.norm 0) (h.outer 0) (h.far 0) ini (h.range 0).1
  have h₁ := S.step (h.norm 0) (h.outer 0) (h.far 0) ini.enter p.exit hm₀ hm₁
  have h₂ := S.step (h.norm 1) (h.outer 1) (h.far 1) p.enter r.exit hm₁ hm₂
  have h₃ := S.step (h.norm 2) (h.outer 2) (h.far 2) r.enter exit hm₂ hx
  linarith only [st,h₁.first ini.near,h₂.second,h₃.third]

theorem Scheme.share (S : Scheme f target) (h : Band t q 6)
    {s : Square} (e : Band u s 6) (he : e.site 0 = h.site 2)
    {b w z v : ℝ} {y : Rates} (ht : Lead f t z) (hu : Lead f u v)
    (exit : Outgoing (h.site 3) b w) (hy : S.active w y) :
    (t.θ+z+u.θ+v)/2+y.four ≤ b := by
  obtain ⟨a,r,p⟩ := h.split_line 2 3 (by decide)
  obtain ⟨x,_,hx,_⟩ := S.cover r p.height
  have h₁ := S.corner h ht p.exit hx
  obtain ⟨a',r',st⟩ := starter e.left (e.norm 0) (e.outer 0) (e.before 0)
  have hz := hu (e.norm 0) (e.outer 0) (e.far 0) st (e.range 0).1
  obtain ⟨x',_,hx',_⟩ := S.cover r' (abs_le.mpr ⟨by linarith only [st.near],st.far⟩)
  have out : Outgoing (e.site 0) a r := by rw [he]; exact p.exit
  have h₂ := S.step (e.norm 0) (e.outer 0) (e.far 0) st.enter out hx' hx
  have h₃ := S.step (h.norm 3) (h.outer 3) (h.far 3) p.enter exit hx hy
  linarith only [h₁,hz,h₂.first st.near,h₃.last]

theorem Scheme.balance (S : Scheme f target) {O : Fin 8 → Square} {s : ℝ}
    (h : ThreeCore q t u O s 2 2 4) (hs : s ≤ R^2)
    {z w v r : ℝ} (ht : Lead f t z) (hu : Lead f u w)
    (hq : Lead f (mirror (jump q 1)) v) (hr : Lead f (mirror (jump t 1)) r) :
    z+w+v+r+(u.θ-q.θ)+2*target ≤ 6*π := by
  let A : Band t (jump q 1) 6 := h.tqBand hs
  let B : Band u (jump t 1) 6 := h.utBand hs
  obtain ⟨a,k,e⟩ := A.split_line 3 4 (by decide)
  obtain ⟨x,y,hx,hy,hz⟩ := S.cover k e.height
  have left := S.share A B (by rfl) ht hu e.exit hx
  have out : Outgoing (B.reflect.site 3) (π-a) (-k) := e.enter.mirror
  have right := S.share B.reflect A.reflect (by rfl) hr hq out hy
  simp only [mirror,jump,Int.cast_one,one_mul] at right
  linarith only [left,right,hz]

end
end ElevenPilot.Pressure
