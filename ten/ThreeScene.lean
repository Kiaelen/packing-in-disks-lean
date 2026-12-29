module

public import ThreeWindow
public import ThreeTables
public import ThreeNormalize
public import ThreeTriad
public import ThreePhase
public import ThreeCyclic

@[expose] public section
/-!
# The cyclic three-square problem after choosing fixed phases

One count triple works simultaneously for every cut admitted by each
phase. This is what permits adaptive refinement of the center boxes.
-/
namespace Twelve.Three
open Real
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

structure Trip where
  x : ℕ
  y : ℕ
  z : ℕ

structure Scene (m : Trip) (q r s : Square) (T : Finset ℝ) : Prop where
  iq : Small q
  ir : Small r
  isq : Small s
  mq : Marked T q
  mr : Marked T r
  ms : Marked T s
  qr : ∀ p, q.inside p → ¬r.inside p
  rs : ∀ p, r.inside p → ¬s.inside p
  sq : ∀ p, s.inside p → ¬q.inside p
  ab : q.θ ≤ r.θ
  bc : r.θ ≤ s.θ
  ca : s.θ ≤ q.θ+2*π
  gaps : ∀ L U M V N W : ℝ, Holds T q L U → Holds T r M V → Holds T s N W →
    Gap q.θ r.θ U M m.x ∧ Gap r.θ s.θ V N m.y ∧ Gap s.θ (q.θ+2*π) W L m.z ∧
    Gap r.θ (q.θ+2*π) V L (7-m.x) ∧ Gap s.θ (r.θ+2*π) W M (7-m.y) ∧
    Gap q.θ s.θ U N (7-m.z)

theorem Small.inner {q : Square} (e : Small q) : Inner q :=
  ⟨e.1,e.2.1,e.2.2.1,e.2.2.2.1⟩

private theorem holds_down {T : Finset ℝ} {q : Square} {L U : ℝ}
    (h : Holds T (lift q) L U) : Holds T q L U := by
  rcases h with ⟨h1,h2,h3⟩|h
  · refine .inl ⟨h1,h2,?_⟩
    intro x hx k
    have e := h3 x hx (k+1)
    simp only [lift,Int.cast_add,Int.cast_one] at e
    rcases e with e|e
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  · exact .inr h

private theorem gap_up {A B U L : ℝ} {k : ℕ} (h : Gap A B U L k) :
    Gap (A+2*π) (B+2*π) U L k := by
  rcases h with h|h
  · exact .inl h
  exact .inr (by linarith)

theorem Scene.rotate {m : Trip} {q r s : Square} {T : Finset ℝ}
    (e : Scene m q r s T) : Scene ⟨m.y,m.z,m.x⟩ r s (lift q) T := by
  refine ⟨e.ir,e.isq,e.iq,e.mr,e.ms,?_,e.rs,sep_lift e.sq,?_,e.bc,e.ca,?_,?_⟩
  · intro t ht
    obtain ⟨o,ho,hm,hd⟩ := e.mq t ht
    exact ⟨o,ho,hm,fun p hp => hd p ((lift_inside q p).mp hp)⟩
  · exact fun p hp => e.qr p ((lift_inside q p).mp hp)
  · exact add_le_add_left e.ab _
  · intro M V N W L U hr hs hq
    obtain ⟨g1,g2,g3,g4,g5,g6⟩ := e.gaps L U M V N W (holds_down hq) hr hs
    exact ⟨g2,g3,gap_up g1,g5,gap_up g6,g4⟩

def Closed (m v : Trip) : Prop := ∀ (q r s : Square) (T : Finset ℝ),
  Scene m q r s T → Fits (body (rows v.x)) q → Fits (body (rows v.y)) r →
  Fits (body (rows v.z)) s → False

def root : Trip := ⟨0,0,0⟩

private theorem fits_root {q : Square} (h : Small q) : Fits (body (rows 0)) q := by
  change Fits ⟨0,0,80657,80657⟩ q
  simp only [Fits,Int.cast_zero,Int.cast_ofNat]
  have e := h.inner
  unfold Inner at e
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem scene_reduction
    (close : ∀ a b c, a+b+c=7 → a ≤ b → a < c → Closed ⟨a,b,c⟩ root) :
    TripleTest := by
  intro q r s iq ir isq ab bc ca qr rs sq T hT hD hM
  have h1 := spacing iq.inner ir.inner qr ab
  have h2 := spacing ir.inner isq.inner rs bc
  have h3 := spacing isq.inner (show Inner (lift q) from iq.inner) (sep_lift sq) ca
  obtain ⟨a,b,c,he,hg⟩ := three_markers_all q.θ r.θ s.θ h1 h2 h3
    (phase q) (phase r) (phase s) (phase_range q) (phase_range r) (phase_range s) T hT hD
  have e : Scene ⟨a,b,c⟩ q r s T := by
    refine ⟨iq,ir,isq,?_,?_,?_,qr,rs,sq,ab,bc,ca,hg⟩
    · intro t ht
      obtain ⟨o,ho,hm,hq,_⟩ := hM t ht
      exact ⟨o,ho,hm,hq⟩
    · intro t ht
      obtain ⟨o,ho,hm,_,hr,_⟩ := hM t ht
      exact ⟨o,ho,hm,hr⟩
    · intro t ht
      obtain ⟨o,ho,hm,_,_,hs⟩ := hM t ht
      exact ⟨o,ho,hm,hs⟩
  let P := fun a b c : ℕ => ∃ q r s : Square, Scene ⟨a,b,c⟩ q r s T
  have cyc (a b c : ℕ) (h : P a b c) : P b c a := by
    obtain ⟨x,y,z,g⟩ := h
    exact ⟨y,z,lift x,g.rotate⟩
  obtain ⟨a',b',c',he',h1',h2',h3',q',r',s',e'⟩ := cyc3 cyc ⟨a,b,c,he,q,r,s,e⟩
  exact close a' b' c' he' h1' (by omega) q' r' s' T e'
    (fits_root e'.iq) (fits_root e'.ir) (fits_root e'.isq)
