module
public import ShortAngle

@[expose] public section

/-! ## Connecting complete covers with the angular prices -/
namespace ElevenPilot.Short
open Real Twelve
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

structure Mark where
  start : ℤ
  stop : ℤ
  rail : Rail

def Mark.site (m : Mark) (P : Quad) : Site :=
  ⟨P,m.start,m.stop,m.rail.low,m.rail.high.inv⟩

def Mark.checked (m : Mark) (t : Vertex) (P : Quad) :=
  m.rail.verify t P && (m.site P).check

structure Patch where
  zone : Slice
  left : Mark
  right : Mark

def Patch.check (p : Patch) (t : Vertex) :=
  p.zone.check &&
  p.left.checked t p.zone.left.box &&
  p.right.checked t p.zone.right.box

def column (A : ℕ → Patch) (i : ℕ) :=
  let p := A (i/2)
  if i%2=0 then p.left.site p.zone.left.box else p.right.site p.zone.right.box

def RailReady (t : Vertex) (P : Site) (q : Square) : Prop :=
  P.Holds q ∧ ∃ near, Level t.X t.Y near q.a q.b (P.arrive.rate q) (-P.leave.rate q)

def Span (A : ℕ → Patch) (t : Vertex) (i j : ℕ) (a b : ℤ) : Prop :=
  ∀ {q : Square}, Normalized q → ¬Inner q → inWall q → (a:ℝ) ≤ localY q →
    localY q ≤ b → ∃ k, 2*i≤k ∧ k<2*j ∧ RailReady t (column A k) q

variable {A : ℕ → Patch} {a b c : ℤ} {i j k : ℕ} {t : Vertex}

theorem Mark.ready {p : Mark} {W : Strip} {q : Square}
    (h : Normalized q) (g : W.Has (localX q) (localY q))
    (ok : p.checked t W.box = true) : RailReady t (p.site W.box) q := by
  rw [checked,Bool.and_eq_true] at ok
  refine ⟨holds h (Strip.encloses g) ok.2,p.rail.near,?_⟩
  simp only [site,Price.rate_inv,neg_neg]
  exact Rail.valid_of g ok.1

theorem block (h : ((A i).check t &&
    decide ((A i).zone.span.y=a ∧ (A i).zone.span.z=b))=true) : Span A t i (i+1) a b := by
  intro q hn ho hw hl hr
  simp only [Patch.check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hv,hx⟩,hy⟩,ha,hb⟩ := h
  rw [←ha] at hl
  rw [←hb] at hr
  rcases Slice.cover hn ho hw hl hr hv with z|z
  · refine ⟨2*i,by omega,by omega,?_⟩
    unfold column
    rw [show 2*i/2=i by omega,show 2*i%2=0 by omega]
    exact Mark.ready hn z hx
  · refine ⟨2*i+1,by omega,by omega,?_⟩
    unfold column
    rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega]
    exact Mark.ready hn z hy

theorem blocks (x : Span A t i j a b) (y : Span A t j k b c) (h : i≤j ∧ j≤k) :
    Span A t i k a c := by
  intro q hn ho hw hl hr
  rcases le_total (localY q) (b:ℝ) with e|e
  · obtain ⟨r,p,g,u⟩ := x hn ho hw hl e
    exact ⟨r,p,by omega,u⟩
  · obtain ⟨r,p,g,u⟩ := y hn ho hw e hr
    exact ⟨r,by omega,g,u⟩

theorem complete {q : Square} (h : Span A t 0 i (-1066000) 1066000)
    (hn : Normalized q) (ho : ¬Inner q) (hw : inWall q) :
    ∃ k, k<2*i ∧ RailReady t (column A k) q := by
  obtain ⟨hl,hr⟩ := range_outer hn hw
  obtain ⟨k,_,a,b⟩ := h hn ho hw (by push_cast; exact hl) (by push_cast; exact hr)
  exact ⟨k,a,b⟩

structure Edge where
  source : ℕ → Site
  target : ℕ → Site
  cols : ℕ
  gap : ℤ
  bias : ℤ

def Edge.cost (E : Edge) (i j : ℕ) (code : ℕ) :=
  let P := E.source i
  let Q := E.target j
  pass P.left Q.right E.bias (P.first-Q.last+E.gap) code

def Edge.Valid (E : Edge) (a b : ℕ) : Prop :=
  ∀ k, a≤k → k<b → ∃ n, E.cost (k/E.cols) (k%E.cols) n=true

variable {E : Edge}

theorem single (n : ℕ) (h : E.cost (i/E.cols) (i%E.cols) n=true) : E.Valid i (i+1) := by
  intro k l r
  rw [show k=i by omega]
  exact ⟨n,h⟩

theorem merge (h : E.Valid i j) (g : E.Valid j k) : E.Valid i k := by
  intro r l u
  rcases lt_or_ge r j with e|e
  · exact h _ l e
  · exact g _ e u

theorem Edge.Valid.run {q o : Square} {n : ℕ} (h : E.Valid 0 (n*E.cols))
    (hi : i<n) (hj : j<E.cols) (hq : Enclosed (E.source i).body q)
    (ho : Enclosed (E.target j).body o) (wq : wide q) (wo : wide o)
    (sep : ∀ z, q.inside z → ¬o.inside z)
    (g : degrees ((E.source i).first-(E.target j).last+E.gap) ≤ o.θ-q.θ) :
    (E.source i).leave.rate q+(E.target j).arrive.rate o+(E.bias:ℝ)/10^8 ≤ o.θ-q.θ := by
  have hlt : j+E.cols*i<n*E.cols := by
    have hk := Nat.mul_le_mul_left E.cols hi
    rw [Nat.mul_succ,mul_comm E.cols n] at hk
    omega
  obtain ⟨w,c⟩ := h (j+E.cols*i) (by omega) hlt
  rw [Nat.add_mul_div_left _ _ (by omega : 0<E.cols),
    Nat.div_eq_of_lt hj,zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj] at c
  exact pass_sound (P:=(E.source i).left) (Q:=(E.target j).right) hq ho wo wq sep g c

end
end ElevenPilot.Short
